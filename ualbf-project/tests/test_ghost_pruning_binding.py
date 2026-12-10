import json
import os
import subprocess
import tempfile
from pathlib import Path
from unittest import mock

import pytest

import auditor
import cert_util
import cli_util
from auditor_lib.manifest import _populate_bindings

project_dir = Path(__file__).parent.parent


def test_ghost_pruning_bindings_match_verification_lib_required_functions():
    """
    Verify exact set parity between GHOST_PRUNING_BINDINGS keys in auditor_lib/env.py
    and the canonical REQUIRED_GHOST_FUNCTIONS exposed by verification_lib.
    """
    native_lib = cert_util.require_verification_lib()
    canonical = native_lib.required_ghost_functions()
    assert len(canonical) == len(set(canonical)), (
        "verification_lib.required_ghost_functions() contains duplicate entries"
    )
    assert set(auditor.GHOST_PRUNING_BINDINGS.keys()) == set(canonical)
    assert set(cert_util.required_ghost_functions()) == set(canonical)


def test_populate_bindings_rejects_ghost_function_drift(tmp_path):
    """Verify _populate_bindings fails fast if GHOST_PRUNING_BINDINGS drifts from verification_lib."""
    drifted = dict(auditor.GHOST_PRUNING_BINDINGS)
    drifted.pop("scale_bound_ceil")
    manifest: dict[str, object] = {"theorems": []}
    with (
        mock.patch.object(auditor, "GHOST_PRUNING_BINDINGS", drifted),
        pytest.raises(cli_util.CLIInputError, match="do not match"),
    ):
        _populate_bindings(manifest, str(tmp_path), str(tmp_path), lambda *_: None)


def test_ghost_pruning_bindings_present_in_manifest():
    """
    Verify that auditor.generate_manifest() populates ghost_pruning_bindings
    in proof_manifest.json with Lean 4 theorem identifiers and SHA-256 hashes.
    """
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_path = Path(tmpdir)
        # Create dummy bounds_manifest.json
        bounds_path = tmp_path / "bounds_manifest.json"
        with open(bounds_path, "w") as f:
            json.dump(
                {
                    "omega_bounds": {
                        "prasad_sunitha": {
                            "proof_bound": 10,
                            "engine_justified_gap": 0,
                            "is_axiomatic": False,
                        },
                        "hagis1982": {
                            "proof_bound": 10,
                            "engine_justified_gap": 0,
                            "is_axiomatic": False,
                        },
                    },
                    "search_bounds": {
                        "target_min_log10": {"value": 35, "is_axiomatic": False},
                        "target_max_log10": {"value": 37, "is_axiomatic": False},
                        "sieve_limit": {"value": 1000, "is_axiomatic": False},
                        "max_exponent": {"value": 4, "is_axiomatic": False},
                        "prefix_stop_threshold": {
                            "value": 100,
                            "is_axiomatic": False,
                        },
                        "pollard_rho": {
                            "iteration_limit": 100,
                            "batch_size": 10,
                            "is_axiomatic": False,
                        },
                        "raycast": {
                            "chunk_size": 10,
                            "is_axiomatic": False,
                        },
                    },
                    "euler_ceiling": {"num": 2, "den": 1, "is_axiomatic": False},
                    "overflow_threshold": {
                        "num": 2,
                        "den": 1,
                        "is_axiomatic": False,
                    },
                },
                f,
            )

        (tmp_path / "lean4-proofs").mkdir(parents=True, exist_ok=True)
        (tmp_path / "rust-engine/src").mkdir(parents=True, exist_ok=True)
        with open(tmp_path / "rust-engine/src/verus_proofs.rs", "w") as f:
            f.write("verus! {}")

        # Mock check functions so auditor succeeds
        with (
            mock.patch("auditor.check_lean_environment", return_value=True),
            mock.patch("auditor.check_documentation", return_value=True),
            mock.patch("auditor.check_imports", return_value=True),
            mock.patch(
                "subprocess.run",
                return_value=mock.Mock(
                    returncode=0,
                    stdout="depends on axioms: [propext, Classical.choice, Quot.sound]",
                    stderr="",
                ),
            ),
        ):
            auditor.generate_manifest(repo_root=tmpdir)

        with open(tmp_path / "proof_manifest.json") as f:
            manifest = json.load(f)

        assert "ghost_pruning_bindings" in manifest
        gb = manifest["ghost_pruning_bindings"]
        assert len(gb) == len(auditor.GHOST_PRUNING_BINDINGS)
        assert "check_starvation_kill" in gb
        assert "check_abundancy_overflow" in gb
        assert "lean_abundancy_starvation_theorem" in gb
        assert "check_cdg_forced_kill" in gb
        assert "lemma_sigma_multiplicative" in gb

        # Verify that each binding points to a Lean theorem and SHA-256 hash
        starv_binding = gb["check_starvation_kill"]
        assert (
            starv_binding["lean_theorem"]
            == "UALBF.QPN.AbundancyBound.abundancy_starvation"
        )
        assert len(starv_binding["theorem_hash"]) == 64

        # Ensure no non-CDG ghost function uses zsigmondy_forced_exclusion as a fallback
        for fn_name, binding in gb.items():
            if fn_name != "check_cdg_forced_kill":
                assert (
                    binding["lean_theorem"]
                    != "UALBF.Engine.CyclotomicGraph.zsigmondy_forced_exclusion"
                )


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_missing_ghost_binding_fails_cargo_build(isolated_workspace):
    """
    Test that if a required ghost pruning assumption binding is removed from
    ghost_pruning_bindings, cargo check fails to compile the engine.
    """
    ws_project = isolated_workspace.project_dir
    manifest_path = ws_project / "proof_manifest.json"

    with open(manifest_path) as f:
        manifest = json.load(f)

    if "ghost_pruning_bindings" in manifest:
        manifest["ghost_pruning_bindings"].pop("check_starvation_kill", None)

    with open(manifest_path, "w") as f:
        json.dump(manifest, f)

    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(ws_project / "rust-engine"),
        env=isolated_workspace.env(),
        capture_output=True,
        text=True,
    )

    assert res.returncode != 0
    assert (
        "Search pruning assumption 'check_starvation_kill' lacks a matching Lean 4 manifest entry"
        in res.stderr
    )


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_mismatched_ghost_theorem_hash_fails_cargo_build(isolated_workspace):
    """
    Test that if a theorem hash in ghost_pruning_bindings does not match the theorem's checksum,
    cargo check fails compilation with a SHA-256 hash mismatch error.
    """
    ws_project = isolated_workspace.project_dir
    manifest_path = ws_project / "proof_manifest.json"

    with open(manifest_path) as f:
        manifest = json.load(f)

    if (
        "ghost_pruning_bindings" in manifest
        and "check_starvation_kill" in manifest["ghost_pruning_bindings"]
    ):
        manifest["ghost_pruning_bindings"]["check_starvation_kill"]["theorem_hash"] = (
            "0" * 64
        )

    with open(manifest_path, "w") as f:
        json.dump(manifest, f)

    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(ws_project / "rust-engine"),
        env=isolated_workspace.env(),
        capture_output=True,
        text=True,
    )

    assert res.returncode != 0
    assert (
        "SHA-256 hash mismatch for Lean theorem 'UALBF.QPN.AbundancyBound.abundancy_starvation'"
        in res.stderr
    )
