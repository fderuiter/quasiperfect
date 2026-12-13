"""End-to-end tests for Validator.lean manifest proof_files parity and compiled .olean axiom auditing."""

import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from verify_cert import _build_validator_env, find_lean_validator


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _require_validator_and_lean() -> tuple[str, str]:
    validator_bin = find_lean_validator()
    if not validator_bin:
        pytest.skip("Compiled Lean 4 validator binary not built")
    lean_bin = shutil.which("lean")
    if not lean_bin:
        pytest.skip("Lean 4 compiler not on PATH")
    return validator_bin, lean_bin


def _compile_lean_module(
    lean_bin: str, proof_dir: Path, rel_file: str, *, extra_lean_path: str = ""
) -> Path:
    src = proof_dir / rel_file
    out_lib = proof_dir / ".lake" / "build" / "lib" / "lean"
    olean = out_lib / rel_file.replace(".lean", ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    lean_path_parts = [str(out_lib)]
    if extra_lean_path:
        lean_path_parts.append(extra_lean_path)
    env["LEAN_PATH"] = os.pathsep.join(lean_path_parts)
    proc = subprocess.run(
        [lean_bin, "-R", str(proof_dir), "-o", str(olean), str(src)],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )
    assert proc.returncode == 0, (
        f"Failed to compile {rel_file}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    return olean


def _run_validator_manifest(
    validator_bin: str, manifest_path: Path, *, extra_env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    base_dir = str(Path(__file__).resolve().parent.parent)
    env = _build_validator_env(base_dir)
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        [validator_bin, "--verify-manifest", str(manifest_path)],
        capture_output=True,
        text=True,
        env=env,
        timeout=120,
    )


def _create_mini_workspace(tmp_path: Path, lean_bin: str) -> tuple[Path, Path]:
    """Create a minimal self-contained proof workspace with compiled .olean modules."""
    proof_dir = tmp_path / "lean4-proofs"
    ualbf_dir = proof_dir / "UALBF"
    cert_dir = ualbf_dir / "Certificate"
    cert_dir.mkdir(parents=True, exist_ok=True)

    # Module with doc comments, nested block comments, and string literals mentioning sorry/admit
    core_src = (
        "/-! Doc comment: zero `sorry`s and zero `admit`s.\n"
        "    Nested /- block sorry comment -/ ends here. -/\n"
        "-- line comment mentioning sorry and admit\n"
        "namespace UALBF.Certificate.CoreTest\n"
        'def label : String := "sorry admit"\n'
        "theorem core_ok : True := trivial\n"
        "end UALBF.Certificate.CoreTest\n"
    )
    core_rel = "UALBF/Certificate/CoreTest.lean"
    (proof_dir / core_rel).write_text(core_src, encoding="utf-8")

    # Shard module NOT referenced in manifest.theorems (tests proof_files parity)
    shard_src = (
        "namespace UALBF.Certificate.CertShardTest\n"
        "theorem shard_ok : 1 + 1 = 2 := rfl\n"
        "end UALBF.Certificate.CertShardTest\n"
    )
    shard_rel = "UALBF/Certificate/CertShardTest.lean"
    (proof_dir / shard_rel).write_text(shard_src, encoding="utf-8")

    # Conjectural module with explicit hypothesis parameter (standard axioms only)
    conj_src = (
        "namespace UALBF.ConjecturalTest\n"
        "def ToyHypothesis : Prop := True\n"
        "theorem cond_ok (_h : ToyHypothesis) : True := trivial\n"
        "end UALBF.ConjecturalTest\n"
    )
    conj_rel = "UALBF/ConjecturalTest.lean"
    (proof_dir / conj_rel).write_text(conj_src, encoding="utf-8")

    for rel in (core_rel, shard_rel, conj_rel):
        _compile_lean_module(lean_bin, proof_dir, rel)

    manifest = {
        "proof_files": [
            {"file": core_rel, "checksum": _sha256_file(proof_dir / core_rel)},
            {"file": shard_rel, "checksum": _sha256_file(proof_dir / shard_rel)},
            {"file": conj_rel, "checksum": _sha256_file(proof_dir / conj_rel)},
        ],
        "theorems": [
            {
                "name": "UALBF.Certificate.CoreTest.core_ok",
                "file": core_rel,
                "status": "proven",
                "checksum": _sha256_file(proof_dir / core_rel),
            },
            {
                "name": "UALBF.ConjecturalTest.cond_ok",
                "file": conj_rel,
                "status": "conjectural",
                "hypothesis_dependency": "ToyHypothesis",
                "checksum": _sha256_file(proof_dir / conj_rel),
            },
        ],
    }
    # Validator tooling files should be skipped by the disk walk (not treated as unmanifested proof files)
    (proof_dir / "Validator.lean").write_text(
        "-- validator entrypoint\n", encoding="utf-8"
    )
    validator_lib_dir = proof_dir / "Validator"
    validator_lib_dir.mkdir(exist_ok=True)
    (validator_lib_dir / "Sha256.lean").write_text(
        "-- validator sha256\n", encoding="utf-8"
    )

    manifest_path = tmp_path / "proof_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    return manifest_path, proof_dir


def test_validator_verifies_proof_files_comments_and_conjectural_isolation(
    tmp_path: Path,
) -> None:
    validator_bin, lean_bin = _require_validator_and_lean()
    manifest_path, _ = _create_mini_workspace(tmp_path, lean_bin)

    proc = _run_validator_manifest(validator_bin, manifest_path)
    assert proc.returncode == 0, f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    assert "3 proof files" in proc.stdout
    assert "1 proven theorems" in proc.stdout
    assert "1 conjectural theorems" in proc.stdout


def test_validator_rejects_tampered_unchecked_shard_file(tmp_path: Path) -> None:
    validator_bin, lean_bin = _require_validator_and_lean()
    manifest_path, proof_dir = _create_mini_workspace(tmp_path, lean_bin)

    shard_path = proof_dir / "UALBF/Certificate/CertShardTest.lean"
    shard_path.write_text(
        shard_path.read_text(encoding="utf-8") + "\n-- tampered\n",
        encoding="utf-8",
    )

    proc = _run_validator_manifest(validator_bin, manifest_path)
    assert proc.returncode != 0
    assert "Checksum mismatch for proof file" in proc.stderr
    assert "CertShardTest.lean" in proc.stderr


def test_validator_rejects_unmanifested_lean_file_on_disk(tmp_path: Path) -> None:
    validator_bin, lean_bin = _require_validator_and_lean()
    manifest_path, proof_dir = _create_mini_workspace(tmp_path, lean_bin)

    stray = proof_dir / "UALBF/StrayUnmanifested.lean"
    stray.write_text("theorem stray : True := trivial\n", encoding="utf-8")

    proc = _run_validator_manifest(validator_bin, manifest_path)
    assert proc.returncode != 0
    assert "Unmanifested proof source file found on disk" in proc.stderr
    assert "UALBF/StrayUnmanifested.lean" in proc.stderr


def test_validator_rejects_conjectural_without_hypothesis_dependency(
    tmp_path: Path,
) -> None:
    validator_bin, lean_bin = _require_validator_and_lean()
    manifest_path, _ = _create_mini_workspace(tmp_path, lean_bin)

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    for thm in manifest["theorems"]:
        if thm["status"] == "conjectural":
            thm.pop("hypothesis_dependency", None)
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    proc = _run_validator_manifest(validator_bin, manifest_path)
    assert proc.returncode != 0
    assert "missing required 'hypothesis_dependency'" in proc.stderr


def test_validator_rejects_native_decide_via_compiled_olean_axiom_audit(
    tmp_path: Path,
) -> None:
    validator_bin, lean_bin = _require_validator_and_lean()
    manifest_path, proof_dir = _create_mini_workspace(tmp_path, lean_bin)

    bad_rel = "UALBF/Certificate/NativeDecideBad.lean"
    bad_path = proof_dir / bad_rel
    bad_path.write_text(
        "namespace UALBF.Certificate.NativeDecideBad\n"
        "theorem bad_native : 2 + 2 = 4 := by native_decide\n"
        "end UALBF.Certificate.NativeDecideBad\n",
        encoding="utf-8",
    )
    _compile_lean_module(lean_bin, proof_dir, bad_rel)

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest["proof_files"].append(
        {"file": bad_rel, "checksum": _sha256_file(bad_path)}
    )
    manifest["theorems"].append(
        {
            "name": "UALBF.Certificate.NativeDecideBad.bad_native",
            "file": bad_rel,
            "status": "proven",
            "checksum": _sha256_file(bad_path),
        }
    )
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    proc = _run_validator_manifest(validator_bin, manifest_path)
    assert proc.returncode != 0
    assert "Lean.ofReduceBool" in proc.stderr or "native_decide" in proc.stderr


def test_validator_rejects_custom_axiom_via_compiled_olean_axiom_audit(
    tmp_path: Path,
) -> None:
    validator_bin, lean_bin = _require_validator_and_lean()
    manifest_path, proof_dir = _create_mini_workspace(tmp_path, lean_bin)

    bad_rel = "UALBF/Certificate/CustomAxiomBad.lean"
    bad_path = proof_dir / bad_rel
    bad_path.write_text(
        "namespace UALBF.Certificate.CustomAxiomBad\n"
        "axiom sneaky_axiom : False\n"
        "theorem bad_thm : False := sneaky_axiom\n"
        "end UALBF.Certificate.CustomAxiomBad\n",
        encoding="utf-8",
    )
    _compile_lean_module(lean_bin, proof_dir, bad_rel)

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest["proof_files"].append(
        {"file": bad_rel, "checksum": _sha256_file(bad_path)}
    )
    manifest["theorems"].append(
        {
            "name": "UALBF.Certificate.CustomAxiomBad.bad_thm",
            "file": bad_rel,
            "status": "proven",
            "checksum": _sha256_file(bad_path),
        }
    )
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    proc = _run_validator_manifest(validator_bin, manifest_path)
    assert proc.returncode != 0
    assert "sneaky_axiom" in proc.stderr


def test_validator_rejects_sorryAx_via_compiled_olean_axiom_audit(
    tmp_path: Path,
) -> None:
    validator_bin, lean_bin = _require_validator_and_lean()
    manifest_path, proof_dir = _create_mini_workspace(tmp_path, lean_bin)

    bad_rel = "UALBF/Certificate/SorryAxBad.lean"
    bad_path = proof_dir / bad_rel
    # Uses `sorryAx` directly (not the `sorry` tactic keyword) to exercise the compiled .olean audit.
    bad_path.write_text(
        "namespace UALBF.Certificate.SorryAxBad\n"
        "theorem bad_sorry_ax : False := sorryAx False false\n"
        "end UALBF.Certificate.SorryAxBad\n",
        encoding="utf-8",
    )
    _compile_lean_module(lean_bin, proof_dir, bad_rel)

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest["proof_files"].append(
        {"file": bad_rel, "checksum": _sha256_file(bad_path)}
    )
    manifest["theorems"].append(
        {
            "name": "UALBF.Certificate.SorryAxBad.bad_sorry_ax",
            "file": bad_rel,
            "status": "proven",
            "checksum": _sha256_file(bad_path),
        }
    )
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    proc = _run_validator_manifest(validator_bin, manifest_path)
    assert proc.returncode != 0
    assert "sorryAx" in proc.stderr
