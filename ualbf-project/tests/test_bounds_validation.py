"""
Tests for bounds validation and synchronization.
"""

import json
import os
import re
import subprocess
import sys
import pytest
import verify_metadata


def is_lean_available():
    lean_sysroot = os.environ.get("LEAN_SYSROOT")
    if lean_sysroot == "DUMMY":
        return False
    if lean_sysroot and os.path.isfile(os.path.join(lean_sysroot, "bin", "lean")):
        return True
    try:
        res = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True)
        return res.returncode == 0 and bool(res.stdout.strip())
    except FileNotFoundError:
        return False


def test_specification_parity():
    # 1. Parse bounds_manifest.json
    bounds_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "bounds_manifest.json"
    )
    with open(bounds_path, "r", encoding="utf-8") as f:
        bounds = json.load(f)

    ps_proof = bounds["omega_bounds"]["prasad_sunitha"]["proof_bound"]
    ps_gap = bounds["omega_bounds"]["prasad_sunitha"]["engine_justified_gap"]
    ps_combined = ps_proof + ps_gap

    hagis_proof = bounds["omega_bounds"]["hagis1982"]["proof_bound"]
    hagis_gap = bounds["omega_bounds"]["hagis1982"]["engine_justified_gap"]
    hagis_combined = hagis_proof + hagis_gap

    div_5_proof = bounds["omega_bounds"]["div_5_coprime_3"]["proof_bound"]
    div_5_gap = bounds["omega_bounds"]["div_5_coprime_3"]["engine_justified_gap"]
    div_5_combined = div_5_proof + div_5_gap

    crt_modulus_product = bounds["crt_obstruction"]["modulus_product"]

    # 2. Parse manifest_constants.rs (active engine constants)
    constants_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "..",
        "rust-engine",
        "src",
        "manifest_constants.rs",
    )

    engine_constants = {}
    if os.path.exists(constants_path):
        with open(constants_path, "r", encoding="utf-8") as f:
            for line in f:
                match = re.match(
                    r"^pub const ([A-Z0-9_]+):\s*[a-z0-9]+\s*=\s*([0-9]+);",
                    line.strip(),
                )
                if match:
                    engine_constants[match.group(1)] = int(match.group(2))

    assert (
        engine_constants.get("PRASAD_SUNITHA_PROOF_BOUND") == ps_proof
    ), "Active constant mismatch for PS proof bound"
    assert (
        engine_constants.get("PRASAD_SUNITHA_BOUND_NO_3_5") == ps_combined
    ), "Active constant mismatch for PS combined bound"
    assert (
        engine_constants.get("DIV_5_COPRIME_3_PROOF_BOUND") == div_5_proof
    ), "Active constant mismatch for div 5 coprime 3 proof bound"
    assert (
        engine_constants.get("DIV_5_COPRIME_3_BOUND") == div_5_combined
    ), "Active constant mismatch for div 5 coprime 3 combined bound"
    assert (
        engine_constants.get("BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND") == hagis_proof
    ), "Active constant mismatch for Hagis proof bound"
    # BASELINE_MIN_PRIME_FACTORS is defined as baseline_proof + baseline_gap in build.rs
    assert (
        engine_constants.get("BASELINE_MIN_PRIME_FACTORS") == hagis_combined
    ), "Active constant mismatch for Hagis combined bound"
    assert hagis_proof == 7, "Expected unconditional Lean-proved baseline bound of 7"
    assert (
        hagis_gap == 0
    ), "Expected zero axiomatic gap now that Hagis & Cohen (1982) is proved in Lean"
    assert bounds["omega_bounds"]["hagis1982"]["is_axiomatic"] is False
    assert bounds["omega_bounds"]["hagis1982"].get("citation") is not None
    assert (
        engine_constants.get("CRT_MODULUS_PRODUCT") == crt_modulus_product
    ), "Active constant mismatch for CRT modulus product"

    # 3. Parse lean_export.rs (generated specifications)
    specs_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "..",
        "rust-engine",
        "src",
        "lean_export.rs",
    )

    spec_constants = {}
    if os.path.exists(specs_path):
        with open(specs_path, "r", encoding="utf-8") as f:
            for line in f:
                match = re.match(
                    r".*pub open spec fn (lean_[a-z0-9_]+)\(\) -> nat \{\s*([0-9]+)\s*\}",
                    line.strip(),
                )
                if match:
                    spec_constants[match.group(1)] = int(match.group(2))

    assert (
        spec_constants.get("lean_prasad_sunitha_bound") == ps_proof
    ), "Spec mismatch for PS proof bound"
    assert (
        spec_constants.get("lean_prasad_sunitha_offset") == ps_gap
    ), "Spec mismatch for PS gap/offset"
    assert (
        spec_constants.get("lean_prasad_sunitha_combined") == ps_combined
    ), "Spec mismatch for PS combined bound"
    assert (
        spec_constants.get("lean_div_5_coprime_3_bound") == div_5_proof
    ), "Spec mismatch for div 5 coprime 3 proof bound"
    assert (
        spec_constants.get("lean_div_5_coprime_3_offset") == div_5_gap
    ), "Spec mismatch for div 5 coprime 3 gap/offset"
    assert (
        spec_constants.get("lean_div_5_coprime_3_combined") == div_5_combined
    ), "Spec mismatch for div 5 coprime 3 combined bound"

    assert (
        spec_constants.get("lean_hagis1982_min_prime_factors") == hagis_proof
    ), "Spec mismatch for Hagis proof bound"
    assert (
        spec_constants.get("lean_hagis1982_offset") == hagis_gap
    ), "Spec mismatch for Hagis gap/offset"
    assert (
        spec_constants.get("lean_hagis1982_combined") == hagis_combined
    ), "Spec mismatch for Hagis combined bound"
    assert (
        spec_constants.get("lean_crt_modulus_product") == crt_modulus_product
    ), "Spec mismatch for CRT modulus product"


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_conjectural_bounds_conflict_fails_build(isolated_workspace):
    """
    Test that if conjectural bounds are active but the ceiling is set below the search floor,
    cargo check fails to compile and describes the conflicting parameters.
    """
    if not is_lean_available():
        pytest.skip(
            "Lean toolchain is absent; skipping mandatory Lean verification test"
        )

    project_dir = isolated_workspace.project_dir
    bounds_path = project_dir / "bounds_manifest.json"

    # Modify bounds_manifest to have active = true and ceiling = 30 (which is less than target_min_log10 = 37)
    bounds_data = json.loads(bounds_path.read_text(encoding="utf-8"))
    bounds_data["conjectural_bounds"] = {
        "active": True,
        "conjecture_name": "ABC Conjecture",
        "target_max_log10_ceiling": 30,
    }
    bounds_path.write_text(json.dumps(bounds_data, indent=2), encoding="utf-8")

    # 1. Run export_lean_specs.py to regenerate specifications inside isolated_workspace
    subprocess.run(
        [
            sys.executable,
            "scripts/export_lean_specs.py",
            "--repo-root",
            str(project_dir),
        ],
        cwd=str(project_dir),
        check=True,
    )

    # 2. Run auditor.py to update proof_manifest.json inside isolated_workspace
    env = isolated_workspace.env()
    env.pop("MOCK_LEAN", None)
    subprocess.run(
        [sys.executable, "auditor.py", "--repo-root", str(project_dir)],
        cwd=str(project_dir),
        env=env,
        check=True,
    )

    # 3. Run cargo check
    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(project_dir / "rust-engine"),
        env=isolated_workspace.env(),
        capture_output=True,
        text=True,
    )

    assert res.returncode != 0
    assert "FATAL: Conflicting bounds parameters detected!" in res.stderr
    assert "target_max_log10_ceiling = 30" in res.stderr
    assert "target_min_log10 = 37" in res.stderr


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_prime_split_threshold_valid_61_success(isolated_workspace):
    """
    Test that configuring the exact baseline prime split threshold (61) builds successfully,
    verifies exact proof baseline equality in lean_export.rs, and generates matching constants.
    """
    if not is_lean_available():
        pytest.skip(
            "Lean toolchain is absent; skipping mandatory Lean verification test"
        )

    project_dir = isolated_workspace.project_dir
    bounds_path = project_dir / "bounds_manifest.json"
    lean_export_path = project_dir / "rust-engine/src/lean_export.rs"
    manifest_constants_rs = project_dir / "rust-engine/src/manifest_constants.rs"
    manifest_constants_lean = project_dir / "lean4-proofs/UALBF/ManifestConstants.lean"

    # Change prime_split_threshold to 61
    bounds_data = json.loads(bounds_path.read_text(encoding="utf-8"))
    bounds_data["search_bounds"]["prime_split_threshold"]["value"] = 61
    bounds_path.write_text(json.dumps(bounds_data, indent=2), encoding="utf-8")

    # 1. Regenerate specifications
    subprocess.run(
        [
            sys.executable,
            "scripts/export_lean_specs.py",
            "--repo-root",
            str(project_dir),
        ],
        cwd=str(project_dir),
        check=True,
    )

    # 2. Run auditor
    env = isolated_workspace.env()
    env.pop("MOCK_LEAN", None)
    subprocess.run(
        [sys.executable, "auditor.py", "--repo-root", str(project_dir)],
        cwd=str(project_dir),
        env=env,
        check=True,
    )

    # 3. Cargo check must succeed
    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(project_dir / "rust-engine"),
        env=isolated_workspace.env(),
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"Cargo check failed with:\n{res.stderr}"

    # 4. Check that lean_export.rs has lean_prime_split_threshold returning 61 and exact equivalence
    export_content = lean_export_path.read_text(encoding="utf-8")
    assert (
        "pub open spec fn lean_prime_split_threshold() -> nat { 61 }" in export_content
    )
    assert (
        "ensures (crate::manifest_constants::PRIME_SPLIT_THRESHOLD as nat) == lean_prime_split_threshold()"
        in export_content
    )

    # 5. Check that ManifestConstants.lean has PRIME_SPLIT_THRESHOLD returning 61
    lean_content = manifest_constants_lean.read_text(encoding="utf-8")
    assert "def PRIME_SPLIT_THRESHOLD : Nat := 61" in lean_content

    # 6. Check that manifest_constants.rs has PRIME_SPLIT_THRESHOLD returning 61
    rs_content = manifest_constants_rs.read_text(encoding="utf-8")
    assert "pub const PRIME_SPLIT_THRESHOLD: u64 = 61;" in rs_content


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_prime_split_threshold_invalid_above_61_fails(isolated_workspace):
    """
    Test that configuring a prime split threshold above 61 (e.g. 67) fails the build.
    """
    project_dir = isolated_workspace.project_dir
    bounds_path = project_dir / "bounds_manifest.json"

    # Change prime_split_threshold to 67
    bounds_data = json.loads(bounds_path.read_text(encoding="utf-8"))
    bounds_data["search_bounds"]["prime_split_threshold"]["value"] = 67
    bounds_path.write_text(json.dumps(bounds_data, indent=2), encoding="utf-8")

    # 1. Spec export must fail
    spec_res = subprocess.run(
        [
            sys.executable,
            "scripts/export_lean_specs.py",
            "--repo-root",
            str(project_dir),
        ],
        cwd=str(project_dir),
        capture_output=True,
        text=True,
    )
    assert spec_res.returncode != 0
    assert "does not equal the baseline of 61" in spec_res.stderr

    # 2. Cargo check must fail
    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(project_dir / "rust-engine"),
        env=isolated_workspace.env(),
        capture_output=True,
        text=True,
    )
    assert res.returncode != 0
    assert (
        "The configured prime split threshold (67) does not equal the baseline of 61"
        in res.stderr
    )


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_prime_split_threshold_invalid_below_61_fails(isolated_workspace):
    """
    Test that setting prime split threshold below 61 (e.g. 59) fails the build.
    """
    project_dir = isolated_workspace.project_dir
    bounds_path = project_dir / "bounds_manifest.json"

    # Change prime_split_threshold to 59
    bounds_data = json.loads(bounds_path.read_text(encoding="utf-8"))
    bounds_data["search_bounds"]["prime_split_threshold"]["value"] = 59
    bounds_path.write_text(json.dumps(bounds_data, indent=2), encoding="utf-8")

    # Spec export must fail
    spec_res = subprocess.run(
        [
            sys.executable,
            "scripts/export_lean_specs.py",
            "--repo-root",
            str(project_dir),
        ],
        cwd=str(project_dir),
        capture_output=True,
        text=True,
    )
    assert spec_res.returncode != 0
    assert "does not equal the baseline of 61" in spec_res.stderr

    # Cargo check must fail
    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(project_dir / "rust-engine"),
        env=isolated_workspace.env(),
        capture_output=True,
        text=True,
    )
    assert res.returncode != 0
    assert (
        "The configured prime split threshold (59) does not equal the baseline of 61"
        in res.stderr
    )


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_prime_split_threshold_invalid_composite_fails(isolated_workspace):
    """
    Test that setting prime split threshold to a composite odd number (e.g. 69) fails the build.
    """
    project_dir = isolated_workspace.project_dir
    bounds_path = project_dir / "bounds_manifest.json"

    # Change prime_split_threshold to 69
    bounds_data = json.loads(bounds_path.read_text(encoding="utf-8"))
    bounds_data["search_bounds"]["prime_split_threshold"]["value"] = 69
    bounds_path.write_text(json.dumps(bounds_data, indent=2), encoding="utf-8")

    # Spec export must fail
    spec_res = subprocess.run(
        [
            sys.executable,
            "scripts/export_lean_specs.py",
            "--repo-root",
            str(project_dir),
        ],
        cwd=str(project_dir),
        capture_output=True,
        text=True,
    )
    assert spec_res.returncode != 0
    assert "does not equal the baseline of 61" in spec_res.stderr

    # Cargo check must fail
    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(project_dir / "rust-engine"),
        env=isolated_workspace.env(),
        capture_output=True,
        text=True,
    )
    assert res.returncode != 0
    assert (
        "The configured prime split threshold (69) does not equal the baseline of 61"
        in res.stderr
    )


def test_trial_division_limit_mismatch_fails_verification(isolated_workspace):
    """
    Test that trial_division_limit mismatch between bounds_manifest.json and ManifestConstants.lean
    causes verify_metadata.py to detect errors.
    """
    project_dir = isolated_workspace.project_dir
    bounds_path = project_dir / "bounds_manifest.json"

    # Modify trial_division_limit in bounds_manifest.json to 5000000 (differs from 10000000 in ManifestConstants.lean)
    bounds_data = json.loads(bounds_path.read_text(encoding="utf-8"))
    bounds_data["search_bounds"]["trial_division_limit"]["value"] = 5000000
    bounds_path.write_text(json.dumps(bounds_data, indent=2), encoding="utf-8")

    # Run verify_metadata main function against isolated workspace
    with pytest.raises(SystemExit) as exc_info:
        verify_metadata.main(base_dir=str(project_dir))
    assert (
        exc_info.value.code == 1
    ), "verify_metadata should exit with status 1 when trial_division_limit is out of sync"

    # Test missing trial_division_limit
    del bounds_data["search_bounds"]["trial_division_limit"]
    bounds_path.write_text(json.dumps(bounds_data, indent=2), encoding="utf-8")
    with pytest.raises(SystemExit) as exc_info_missing:
        verify_metadata.main(base_dir=str(project_dir))
    assert (
        exc_info_missing.value.code == 1
    ), "verify_metadata should exit with status 1 when trial_division_limit is missing"
