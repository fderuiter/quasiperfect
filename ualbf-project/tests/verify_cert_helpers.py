"""Shared test helpers and fixtures for verify_cert test modules."""

import hashlib
import json
import os
import tempfile
from unittest import mock

import pytest

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (
    Encoding,
    PublicFormat,
)


def make_manifest(theorems=None):
    """Return a minimal proof manifest dict."""
    base_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    real_manifest_path = os.path.join(base_dir, "proof_manifest.json")
    proof_files = []
    if os.path.exists(real_manifest_path):
        with open(real_manifest_path, encoding="utf-8") as f:
            real_m = json.load(f)
            proof_files = real_m.get("proof_files", [])

    if not proof_files:
        arith_file = "NumberTheory/Arithmetic.lean"
        arith_path = os.path.join(os.path.dirname(base_dir), arith_file)
        if not os.path.exists(arith_path):
            arith_path = os.path.join(base_dir, "lean4-proofs", arith_file)
        try:
            with open(arith_path, "rb") as f:
                chk = hashlib.sha256(f.read()).hexdigest()
        except Exception:
            chk = "aabbccdd"
        proof_files = [{"file": arith_file, "checksum": chk}]

    if theorems is None:
        name = "UALBF.Pure.Arithmetic.foo"
        file = "NumberTheory/Arithmetic.lean"
        status = "proven"
        file_path = os.path.join(os.path.dirname(base_dir), file)
        if not os.path.exists(file_path):
            file_path = os.path.join(base_dir, "lean4-proofs", file)
        try:
            with open(file_path, "rb") as f:
                content = f.read()
        except Exception:
            content = b"mock content for " + file.encode("utf-8")
        checksum = hashlib.sha256(content).hexdigest()
        theorems = [
            {"name": name, "file": file, "status": status, "checksum": checksum},
        ]
        if not any(pf["file"] == file for pf in proof_files):
            proof_files.append({"file": file, "checksum": checksum})
    else:
        for t in theorems:
            tf = t["file"]
            file_path = os.path.join(base_dir, "lean4-proofs", tf)
            try:
                with open(file_path, "rb") as f:
                    content = f.read()
            except Exception:
                content = b"mock content for " + tf.encode("utf-8")
            if t.get("checksum") in ["x", "y", "allowed"]:
                t["checksum"] = hashlib.sha256(content).hexdigest()
            if not any(pf["file"] == tf for pf in proof_files):
                proof_files.append(
                    {"file": tf, "checksum": hashlib.sha256(content).hexdigest()}
                )

    return {
        "theorems": theorems,
        "proof_files": proof_files,
    }


def sign_payload(payload_str: str) -> tuple[str, str]:
    """Return (public_key_hex, signature_hex) for the given payload string."""
    private_key = Ed25519PrivateKey.generate()
    sig = private_key.sign(payload_str.encode("utf-8"))
    pub = private_key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    return pub.hex(), sig.hex()


def write_mock_manifest_files(tmpdir, manifest):
    """Write mock theorem and proof_files to tmpdir and update their checksums to physical hashes."""
    # Ensure they exist and have matching content-level hashes
    for thm in manifest.get("theorems", []):
        file_path = os.path.join(tmpdir, thm["file"])
        os.makedirs(os.path.dirname(file_path), exist_ok=True)

        real_path = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "lean4-proofs",
            thm["file"],
        )
        if os.path.exists(real_path):
            with open(real_path, "rb") as rf:
                content = rf.read()
        else:
            content = b"mock content for " + thm["file"].encode("utf-8")

        with open(file_path, "wb") as f:
            f.write(content)

        thm["checksum"] = hashlib.sha256(content).hexdigest()

    for pf in manifest.get("proof_files", []):
        file_path = os.path.join(tmpdir, pf["file"])
        os.makedirs(os.path.dirname(file_path), exist_ok=True)

        real_path = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "lean4-proofs",
            pf["file"],
        )
        if os.path.exists(real_path):
            with open(real_path, "rb") as rf:
                content = rf.read()
        else:
            content = b"mock content for " + pf["file"].encode("utf-8")

        with open(file_path, "wb") as f:
            f.write(content)

        pf["checksum"] = hashlib.sha256(content).hexdigest()


_CURRENT_EXPECTED_LOGIC_HASH = ["aabbccdd" * 8]


@pytest.fixture(autouse=True)
def mock_hash_tcb():
    """Mock cert_util.hash_tcb in existing synthetic certificate tests to match expected test hashes."""

    def _mock_tcb(repo_root):
        return _CURRENT_EXPECTED_LOGIC_HASH[0]

    with mock.patch("cert_util.hash_tcb", side_effect=_mock_tcb):
        yield


def build_cert(
    manifest_hash: str,
    verified_logic_hash: str = "aabbccdd" * 8,
    total_branches: int = 42,
    target_max_log10: int = 37,
    target_min_log10: int = 35,
    tamper_sig: bool = False,
    path_ranges: list | None = None,
    sieve_limit: int = 0,
    max_exponent: int = 0,
) -> dict:
    """Construct a minimal valid (or optionally tampered) certificate."""
    _CURRENT_EXPECTED_LOGIC_HASH[0] = verified_logic_hash
    payload = (
        f"{manifest_hash}_{verified_logic_hash}_{total_branches}_{target_max_log10}"
    )
    pub_hex, sig_hex = sign_payload(payload)
    if tamper_sig:
        # Flip first byte of signature
        sig_bytes = bytearray(bytes.fromhex(sig_hex))
        sig_bytes[0] ^= 0xFF
        sig_hex = sig_bytes.hex()
    os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
    return {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "telemetry": {
            "target_min_log10": target_min_log10,
            "target_max_log10": target_max_log10,
            "sieve_limit": sieve_limit,
            "max_exponent": max_exponent,
            "prefix_stop": 100000000000,
            "total_branches_searched": total_branches,
            "abundance_pruned": 5000,
            "search_space_density": 0.0042,
            "phase2_execution_time_ms": 12345,
            "total_execution_time_ms": 13000,
            "raycast_pruned": 100,
            "math_interruptions": 0,
            "path_ranges": (
                path_ranges
                if path_ranges is not None
                else [{"start_bound": [], "end_bound": []}]
            ),
        },
        "signature": sig_hex,
        "public_key": pub_hex,
    }


def write_files(manifest: dict, cert: dict) -> tuple[str, str]:
    """Write manifest and cert to temp files, return (cert_path, manifest_path)."""
    tmpdir = tempfile.mkdtemp()
    cert_path = os.path.join(tmpdir, "formal_certificate.json")
    manifest_path = os.path.join(tmpdir, "proof_manifest.json")
    bounds_path = os.path.join(tmpdir, "bounds_manifest.json")

    # Create dummy bounds manifest
    bounds_content = b'{"dummy": "bounds"}'
    with open(bounds_path, "wb") as f:
        f.write(bounds_content)

    write_mock_manifest_files(tmpdir, manifest)

    if "bounds_manifest_hash" not in manifest:
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()

    manifest_content = json.dumps(manifest)
    manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
    cert["manifest_hash"] = manifest_hash
    # Re-sign with correct manifest hash
    tel = cert["telemetry"]
    total_branches = tel["total_branches_searched"]
    target_max_log10 = tel["target_max_log10"]
    target_min_log10 = tel.get("target_min_log10", 35)
    trace_hash = tel.get("trace_hash", "")
    factorization_depth = tel.get("factorization_depth", 0)
    verified_logic_hash = cert["verified_logic_hash"]
    _CURRENT_EXPECTED_LOGIC_HASH[0] = verified_logic_hash

    map_obj = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "total_branches_searched": total_branches,
        "target_min_log10": target_min_log10,
        "target_max_log10": target_max_log10,
        "trace_hash": trace_hash,
        "factorization_depth": factorization_depth,
    }
    sidecar_hash = (
        tel.get("sidecar_hash")
        or tel.get("sidecar_log_digest")
        or cert.get("sidecar_hash")
        or cert.get("sidecar_log_digest")
    )
    if sidecar_hash:
        map_obj["sidecar_hash"] = sidecar_hash
    sidecar_resolution_hash = tel.get("sidecar_resolution_hash") or cert.get(
        "sidecar_resolution_hash"
    )
    if sidecar_resolution_hash:
        map_obj["sidecar_resolution_hash"] = sidecar_resolution_hash
    if "path_ranges" in tel:
        map_obj["path_ranges"] = tel["path_ranges"]
    elif "inner_paths" in tel:
        map_obj["path_ranges"] = tel["inner_paths"]
    if "math_interruptions" in tel:
        map_obj["math_interruptions"] = tel["math_interruptions"]
    if "bounds_exceeded" in tel:
        map_obj["bounds_exceeded"] = tel["bounds_exceeded"]
    proof_tree_sha256 = tel.get("proof_tree_sha256") or cert.get("proof_tree_sha256")
    if proof_tree_sha256:
        map_obj["proof_tree_sha256"] = proof_tree_sha256
    bundle_manifest_sha256 = tel.get("bundle_manifest_sha256") or cert.get(
        "bundle_manifest_sha256"
    )
    if bundle_manifest_sha256:
        map_obj["bundle_manifest_sha256"] = bundle_manifest_sha256
    payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
    pub_hex, sig_hex = sign_payload(payload)
    cert["signature"] = sig_hex
    cert["public_key"] = pub_hex
    os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

    with open(cert_path, "w", encoding="utf-8") as f:
        json.dump(cert, f)
    with open(manifest_path, "w", encoding="utf-8") as f:
        f.write(manifest_content)
    return cert_path, manifest_path


def ensure_sidecar_validator_bin(tmp_dir: str | os.PathLike[str]) -> str:
    """Return the compiled Lean 4 validator if present, else a lightweight CLI stub."""
    from verifier_lib.proof_tree import find_lean_validator

    project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    vbin = find_lean_validator(project_root)
    if vbin and os.path.isfile(vbin):
        return vbin

    stub_path = os.path.join(os.fspath(tmp_dir), "_stub_sidecar_validator.py")
    with open(stub_path, "w", encoding="utf-8") as f:
        f.write(
            "#!/usr/bin/env python3\n"
            "import sys\n"
            "args = sys.argv[1:]\n"
            'if "--sidecar-resolution" not in args:\n'
            '    sys.stderr.write("missing --sidecar-resolution\\n")\n'
            "    sys.exit(1)\n"
            'if "--target-max-log10" not in args and "--target-bound" not in args:\n'
            '    sys.stderr.write("missing --target-max-log10 or --target-bound\\n")\n'
            "    sys.exit(1)\n"
            "sys.exit(0)\n"
        )
    os.chmod(stub_path, 0o755)
    return stub_path
