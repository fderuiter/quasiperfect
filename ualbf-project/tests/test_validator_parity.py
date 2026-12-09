"""End-to-end parity tests for the standalone Lean 4 Validator (`Validator.lean`)."""

from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
from pathlib import Path

import pytest
from verifier_lib.proof_tree import _build_validator_env, find_lean_validator

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # noqa: E402
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # noqa: E402
    Encoding,
    PublicFormat,
)

PROJECT_DIR = Path(__file__).resolve().parent.parent
LEAN_PROOFS_DIR = PROJECT_DIR / "lean4-proofs"
MANIFEST_PATH = PROJECT_DIR / "proof_manifest.json"


def _make_signed_certificate(manifest_bytes: bytes) -> tuple[str, str]:
    """Build and sign a minimal certificate JSON bound to `manifest_bytes`."""
    manifest_hash = hashlib.sha256(manifest_bytes).hexdigest()
    verified_logic_hash = "0" * 64
    target_min_log10 = 35
    target_max_log10 = 37
    total_branches = 100
    trace_hash = ""
    factorization_depth = 0

    path_ranges: list[dict[str, list[object]]] = [{"start_bound": [], "end_bound": []}]
    math_interruptions = 0

    payload_obj = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "total_branches_searched": total_branches,
        "target_min_log10": target_min_log10,
        "target_max_log10": target_max_log10,
        "trace_hash": trace_hash,
        "factorization_depth": factorization_depth,
        "path_ranges": path_ranges,
        "math_interruptions": math_interruptions,
    }
    payload = json.dumps(payload_obj, separators=(",", ":"), sort_keys=True)
    private_key = Ed25519PrivateKey.generate()
    sig_hex = private_key.sign(payload.encode("utf-8")).hex()
    pub_hex = (
        private_key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
    )

    cert = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "telemetry": {
            "target_min_log10": target_min_log10,
            "target_max_log10": target_max_log10,
            "sieve_limit": 250000,
            "max_exponent": 4,
            "prefix_stop": 100000000000,
            "total_branches_searched": total_branches,
            "abundance_pruned": 5000,
            "search_space_density": 0.0042,
            "phase2_execution_time_ms": 12345,
            "total_execution_time_ms": 13000,
            "raycast_pruned": 100,
            "math_interruptions": math_interruptions,
            "trace_hash": trace_hash,
            "factorization_depth": factorization_depth,
            "path_ranges": path_ranges,
        },
        "signature": sig_hex,
        "public_key": pub_hex,
    }
    return json.dumps(cert), pub_hex


def _run_validator_with_manifest(
    manifest_path: Path, cwd: Path | None = None
) -> subprocess.CompletedProcess[str]:
    validator_bin = find_lean_validator()
    if not validator_bin:
        pytest.skip("Compiled Lean 4 validator binary not built")

    cert_json, pub_hex = _make_signed_certificate(manifest_path.read_bytes())
    env = _build_validator_env(str(PROJECT_DIR))
    env["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
    env["UALBF_PROOF_MANIFEST"] = str(manifest_path)

    return subprocess.run(
        [validator_bin, cert_json],
        cwd=str(cwd or manifest_path.parent),
        env=env,
        capture_output=True,
        text=True,
    )


def _copy_proof_workspace(tmp_path: Path) -> tuple[Path, Path]:
    """Copy proof_manifest.json and lean4-proofs (excluding .lake) into tmp_path."""
    dst_manifest = tmp_path / "proof_manifest.json"
    shutil.copy2(MANIFEST_PATH, dst_manifest)
    dst_lean = tmp_path / "lean4-proofs"
    shutil.copytree(
        LEAN_PROOFS_DIR,
        dst_lean,
        ignore=shutil.ignore_patterns(".lake"),
    )
    return dst_manifest, dst_lean


def _write_minimal_workspace(
    tmp_path: Path,
    lean_content: str,
    *,
    status: str = "proven",
    hypothesis_dependency: str | None = None,
    include_proof_files: bool = True,
) -> Path:
    """Create a minimal standalone proof workspace for targeted Validator tests."""
    lean_dir = tmp_path / "lean4-proofs" / "UALBF"
    lean_dir.mkdir(parents=True, exist_ok=True)
    rel_file = "UALBF/Sample.lean"
    sample_path = tmp_path / "lean4-proofs" / rel_file
    sample_bytes = lean_content.encode("utf-8")
    sample_path.write_bytes(sample_bytes)
    checksum = hashlib.sha256(sample_bytes).hexdigest()

    thm: dict[str, object] = {
        "name": "UALBF.Sample.demo",
        "file": rel_file,
        "status": status,
        "checksum": checksum,
    }
    if hypothesis_dependency is not None:
        thm["hypothesis_dependency"] = hypothesis_dependency

    manifest = {
        "theorems": [thm],
        "proof_files": (
            [{"file": rel_file, "checksum": checksum}] if include_proof_files else []
        ),
    }
    manifest_path = tmp_path / "proof_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest_path


def test_validator_accepts_unmodified_workspace():
    """Validator passes all 46 proof_files and all theorems (including conjectural & doc-comment sorry)."""
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    proof_files_count = len(manifest["proof_files"])
    theorems_count = len(manifest["theorems"])

    proc = _run_validator_with_manifest(MANIFEST_PATH, cwd=PROJECT_DIR)
    assert proc.returncode == 0, f"stderr:\n{proc.stderr}\nstdout:\n{proc.stdout}"
    assert f"All {proof_files_count} proof file checksums verified." in proc.stdout
    assert f"All {theorems_count} theorem entries verified." in proc.stdout
    assert "Seal of Approval granted" in proc.stdout


@pytest.mark.parametrize(
    "helper_rel_path",
    [
        "UALBF/Basic.lean",
        "UALBF/Certificate/Checker.lean",
        "UALBF/QPN/HagisCohenCore.lean",
    ],
)
def test_validator_rejects_modified_helper_proof_file(
    tmp_path: Path, helper_rel_path: str
):
    """Modifying any byte in a helper proof_files entry causes a checksum mismatch failure."""
    dst_manifest, dst_lean = _copy_proof_workspace(tmp_path)
    target = dst_lean / helper_rel_path
    target.write_bytes(target.read_bytes() + b"\n-- tampered\n")

    proc = _run_validator_with_manifest(dst_manifest)
    assert proc.returncode != 0
    assert "Checksum mismatch" in proc.stderr
    assert helper_rel_path in proc.stderr


def test_validator_rejects_unmanifested_lean_file(tmp_path: Path):
    """Adding an unmanifested .lean file under lean4-proofs/UALBF/ fails verification."""
    dst_manifest, dst_lean = _copy_proof_workspace(tmp_path)
    rogue = dst_lean / "UALBF" / "RogueProof.lean"
    rogue.write_text("theorem rogue : True := trivial\n", encoding="utf-8")

    proc = _run_validator_with_manifest(dst_manifest)
    assert proc.returncode != 0
    assert "Unmanifested proof source file" in proc.stderr
    assert "UALBF/RogueProof.lean" in proc.stderr


def test_validator_ignores_lake_and_excluded_infrastructure_files(tmp_path: Path):
    """Files under .lake/ and excluded infra files do not trigger unmanifested-file failures."""
    manifest_path = _write_minimal_workspace(
        tmp_path, "theorem demo : True := trivial\n"
    )
    lean_root = tmp_path / "lean4-proofs"
    (lean_root / "lakefile.lean").write_text("-- infra\n", encoding="utf-8")
    (lean_root / "find_axioms.lean").write_text("-- infra\n", encoding="utf-8")
    (lean_root / "Validator.lean").write_text("-- infra\n", encoding="utf-8")
    lake_sub = lean_root / ".lake" / "packages" / "dummy"
    lake_sub.mkdir(parents=True, exist_ok=True)
    (lake_sub / "Ignored.lean").write_text(
        "theorem x : True := sorry\n", encoding="utf-8"
    )

    proc = _run_validator_with_manifest(manifest_path)
    assert proc.returncode == 0, f"stderr:\n{proc.stderr}\nstdout:\n{proc.stdout}"


def test_validator_strips_comments_and_checks_whole_word_tactics(tmp_path: Path):
    """Comments and non-tactic identifiers containing 'sorry'/'admit' pass; real tactics fail."""
    safe_source = (
        "/-! Doc comment mentioning `sorry` and `admit`.\n"
        "    Nested /- inner sorry admit -/ comment. -/\n"
        "-- Line comment with sorry and admit\n"
        "def sorry_helper : Nat := 1\n"
        "def admitted : Nat := 2\n"
        "theorem demo : True := trivial\n"
    )
    safe_manifest = _write_minimal_workspace(tmp_path / "safe", safe_source)
    proc_safe = _run_validator_with_manifest(safe_manifest)
    assert proc_safe.returncode == 0, f"stderr:\n{proc_safe.stderr}"

    bad_sorry_manifest = _write_minimal_workspace(
        tmp_path / "bad_sorry", "theorem demo : False := by sorry\n"
    )
    proc_sorry = _run_validator_with_manifest(bad_sorry_manifest)
    assert proc_sorry.returncode != 0
    assert "Unverified tactic" in proc_sorry.stderr

    bad_admit_manifest = _write_minimal_workspace(
        tmp_path / "bad_admit", "theorem demo : False := by admit\n"
    )
    proc_admit = _run_validator_with_manifest(bad_admit_manifest)
    assert proc_admit.returncode != 0
    assert "Unverified tactic" in proc_admit.stderr


def test_validator_rejects_empty_proof_files(tmp_path: Path):
    """An empty proof_files list is rejected."""
    manifest_path = _write_minimal_workspace(
        tmp_path,
        "theorem demo : True := trivial\n",
        include_proof_files=False,
    )
    proc = _run_validator_with_manifest(manifest_path)
    assert proc.returncode != 0
    assert "missing proof_files" in proc.stderr


def test_validator_conjectural_requires_non_empty_hypothesis_dependency(tmp_path: Path):
    """Conjectural theorems pass with non-empty hypothesis_dependency and fail when empty/missing."""
    ok_manifest = _write_minimal_workspace(
        tmp_path / "ok_conj",
        "theorem demo : True := trivial\n",
        status="conjectural",
        hypothesis_dependency="ABCConjectureStatement",
    )
    proc_ok = _run_validator_with_manifest(ok_manifest)
    assert proc_ok.returncode == 0, f"stderr:\n{proc_ok.stderr}"

    blank_manifest = _write_minimal_workspace(
        tmp_path / "blank_conj",
        "theorem demo : True := trivial\n",
        status="conjectural",
        hypothesis_dependency="   ",
    )
    proc_blank = _run_validator_with_manifest(blank_manifest)
    assert proc_blank.returncode != 0
    assert "hypothesis_dependency" in proc_blank.stderr

    missing_manifest = _write_minimal_workspace(
        tmp_path / "missing_conj",
        "theorem demo : True := trivial\n",
        status="conjectural",
        hypothesis_dependency=None,
    )
    proc_missing = _run_validator_with_manifest(missing_manifest)
    assert proc_missing.returncode != 0
    assert "hypothesis_dependency" in proc_missing.stderr
