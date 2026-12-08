"""
Tests for verify_cert.py

Covers the PR changes:
- Simplified payload format: "{manifest_hash}_{verified_logic_hash}_{total_branches}_{target_max_log10}"
- Removed environment/lockfile hash verification
- Removed docstrings
"""

import builtins
import hashlib
import json
import os
import sys
import tempfile
import subprocess
from typing import Optional
from unittest import mock
import concurrent.futures
import pytest  # type: ignore

pytest.importorskip("cryptography")

# Import cryptography for creating test keypairs
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey  # type: ignore
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat  # type: ignore

import verify_cert
from verify_cert import (
    verify_certificate,
    check_continuity,
    verify_telemetry_paths,
    canonicalize_trace,
)
import cert_util
from cert_util import (
    load_and_validate_cert,
    CertificateValidationError,
)

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def make_manifest(theorems=None):
    """Return a minimal proof manifest dict."""
    base_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    real_manifest_path = os.path.join(base_dir, "proof_manifest.json")
    proof_files = []
    if os.path.exists(real_manifest_path):
        with open(real_manifest_path, "r", encoding="utf-8") as f:
            real_m = json.load(f)
            proof_files = real_m.get("proof_files", [])

    if not proof_files:
        arith_file = "UALBF/Pure/Arithmetic.lean"
        arith_path = os.path.join(base_dir, "lean4-proofs", arith_file)
        try:
            with open(arith_path, "rb") as f:
                chk = hashlib.sha256(f.read()).hexdigest()
        except Exception:
            chk = "aabbccdd"
        proof_files = [{"file": arith_file, "checksum": chk}]

    if theorems is None:
        name = "UALBF.Pure.Arithmetic.foo"
        file = "UALBF/Pure/Arithmetic.lean"
        status = "proven"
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
    path_ranges: Optional[list] = None,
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
            "sieve_limit": 250000,
            "max_exponent": 4,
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
    if "path_ranges" in tel:
        map_obj["path_ranges"] = tel["path_ranges"]
    elif "inner_paths" in tel:
        map_obj["path_ranges"] = tel["inner_paths"]
    if "math_interruptions" in tel:
        map_obj["math_interruptions"] = tel["math_interruptions"]
    if "bounds_exceeded" in tel:
        map_obj["bounds_exceeded"] = tel["bounds_exceeded"]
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


# ---------------------------------------------------------------------------
# Tests: missing files
# ---------------------------------------------------------------------------


class TestMissingFiles:
    def test_missing_cert_exits_1(self, tmp_path):
        cert_path = str(tmp_path / "nonexistent_cert.json")
        manifest_path = str(tmp_path / "proof_manifest.json")
        # Create manifest but not cert
        with open(manifest_path, "w", encoding="utf-8") as f:
            json.dump(make_manifest(), f)
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_missing_manifest_exits_1(self, tmp_path):
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()
        cert = build_cert(manifest_hash)
        cert_path = str(tmp_path / "formal_certificate.json")
        manifest_path = str(tmp_path / "nonexistent_manifest.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0


# ---------------------------------------------------------------------------
# Tests: manifest hash verification
# ---------------------------------------------------------------------------


class TestManifestHashVerification:
    def test_correct_manifest_hash_passes(self, tmp_path, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        # Should not raise SystemExit
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "signature is valid" in captured.out.lower()

    def test_tampered_manifest_exits(self, tmp_path):
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()
        cert = build_cert(manifest_hash)

        cert_path = str(tmp_path / "formal_certificate.json")
        manifest_path = str(tmp_path / "proof_manifest.json")

        # Put correct manifest hash in cert but different content in file
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with open(manifest_path, "w", encoding="utf-8") as f:
            f.write('{"theorems": []}')  # different content

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0


# ---------------------------------------------------------------------------
# Tests: signature verification
# ---------------------------------------------------------------------------


class TestSignatureVerification:
    def test_valid_signature_passes(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "valid" in captured.out.lower()

    def test_invalid_signature_exits(self, tmp_path):
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()
        cert = build_cert(manifest_hash, tamper_sig=True)

        cert_path = str(tmp_path / "formal_certificate.json")
        manifest_path = str(tmp_path / "proof_manifest.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with open(manifest_path, "w", encoding="utf-8") as f:
            f.write(manifest_content)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_wrong_public_key_exits(self, tmp_path):
        """Signature from one key cannot be verified with a different key."""
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()
        cert = build_cert(manifest_hash)

        # Replace public key with a fresh random key
        different_key = Ed25519PrivateKey.generate()
        wrong_pub = different_key.public_key().public_bytes(
            Encoding.Raw, PublicFormat.Raw
        )
        cert["public_key"] = wrong_pub.hex()

        cert_path = str(tmp_path / "formal_certificate.json")
        manifest_path = str(tmp_path / "proof_manifest.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with open(manifest_path, "w", encoding="utf-8") as f:
            f.write(manifest_content)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_unverified_signature_exits(self, tmp_path):
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()
        cert = build_cert(manifest_hash)
        cert["signature"] = "unverified_signature"

        cert_path = str(tmp_path / "formal_certificate.json")
        manifest_path = str(tmp_path / "proof_manifest.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with open(manifest_path, "w", encoding="utf-8") as f:
            f.write(manifest_content)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0


# ---------------------------------------------------------------------------
# Tests: payload format (PR change — new simple string format)
# ---------------------------------------------------------------------------


class TestPayloadFormat:
    def test_payload_uses_new_format(self, tmp_path):
        """
        The PR changed the payload to canonical JSON.
        Ensure the exact format is expected by signing with the new format and verifying.
        """
        manifest = make_manifest()
        write_mock_manifest_files(str(tmp_path), manifest)
        bounds_content = b'{"dummy": "bounds"}'
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()

        verified_logic_hash = "deadbeef" * 8
        _CURRENT_EXPECTED_LOGIC_HASH[0] = verified_logic_hash
        total_branches = 999
        target_max_log10 = 37
        target_min_log10 = 35
        trace_hash = "dummytrace"
        factorization_depth = 1000000

        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": verified_logic_hash,
            "total_branches_searched": total_branches,
            "target_min_log10": target_min_log10,
            "target_max_log10": target_max_log10,
            "trace_hash": trace_hash,
            "factorization_depth": factorization_depth,
        }
        local_cert = locals().get("cert")
        if local_cert is not None and "path_ranges" in local_cert.get("telemetry", {}):
            map_obj["path_ranges"] = local_cert["telemetry"]["path_ranges"]
        elif local_cert is not None and "inner_paths" in local_cert.get(
            "telemetry", {}
        ):
            map_obj["path_ranges"] = local_cert["telemetry"]["inner_paths"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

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
                "abundance_pruned": 0,
                "search_space_density": 0.0,
                "phase2_execution_time_ms": 0,
                "trace_hash": trace_hash,
                "factorization_depth": factorization_depth,
            },
            "signature": sig_hex,
            "public_key": pub_hex,
        }

        cert_path = str(tmp_path / "cert.json")
        manifest_path = str(tmp_path / "manifest.json")
        bounds_path = str(tmp_path / "bounds_manifest.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with open(manifest_path, "w", encoding="utf-8") as f:
            f.write(manifest_content)
        with open(bounds_path, "wb") as f:
            f.write(bounds_content)

        # Should succeed without SystemExit
        verify_certificate(cert_path, manifest_path)

    def test_old_json_payload_format_fails(self, tmp_path):
        """
        The old payload was a JSON dict; signing with old format must fail verification
        because the verifier now uses the new string format.
        """
        manifest = make_manifest()
        bounds_content = b'{"dummy": "bounds"}'
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()

        verified_logic_hash = "deadbeef" * 8
        total_branches = 999
        target_max_log10 = 37

        # Sign using old JSON format
        old_payload = json.dumps(
            {
                "manifest_hash": manifest_hash,
                "telemetry": {
                    "total_branches_searched": total_branches,
                    "target_max_log10": target_max_log10,
                },
                "verified_logic_hash": verified_logic_hash,
            },
            separators=(",", ":"),
            sort_keys=True,
        )
        pub_hex, sig_hex = sign_payload(old_payload)

        cert = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": verified_logic_hash,
            "telemetry": {
                "target_min_log10": 35,
                "target_max_log10": target_max_log10,
                "sieve_limit": 250000,
                "max_exponent": 4,
                "prefix_stop": 100000000000,
                "total_branches_searched": total_branches,
                "abundance_pruned": 0,
                "search_space_density": 0.0,
                "phase2_execution_time_ms": 0,
            },
            "signature": sig_hex,
            "public_key": pub_hex,
        }

        cert_path = str(tmp_path / "cert.json")
        manifest_path = str(tmp_path / "manifest.json")
        bounds_path = str(tmp_path / "bounds_manifest.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with open(manifest_path, "w", encoding="utf-8") as f:
            f.write(manifest_content)
        with open(bounds_path, "wb") as f:
            f.write(bounds_content)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0


# ---------------------------------------------------------------------------
# Tests: manifest theorem checking
# ---------------------------------------------------------------------------


class TestTheoremChecking:
    def test_no_sorries_passes(self, capsys):
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.Foo",
                    "file": "F.lean",
                    "status": "proven",
                    "checksum": "x",
                },
                {
                    "name": "UALBF.Bar",
                    "file": "F.lean",
                    "status": "proven",
                    "checksum": "y",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "0 sorries" in captured.out

    def test_sorry_theorem_exits(self, tmp_path):
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.Foo",
                    "file": "F.lean",
                    "status": "proven",
                    "checksum": "x",
                },
                {
                    "name": "UALBF.BrokenTheorem",
                    "file": "B.lean",
                    "status": "sorry",
                    "checksum": "z",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_axiom_theorem_exits(self, tmp_path):
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.SomeAxiom",
                    "file": "A.lean",
                    "status": "axiom",
                    "checksum": "a",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_allowed_axiom_rust_is_prime_sound_passes(self, capsys):
        """UALBF.FFI.rust_is_prime_sound is no longer whitelisted, so this should fail."""
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.FFI.rust_is_prime_sound",
                    "file": "FFI.lean",
                    "status": "axiom",
                    "checksum": "allowed",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        # Should exit due to zero-axiom policy

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_multiple_sorries_all_reported(self, tmp_path, capsys):
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.Foo",
                    "file": "F.lean",
                    "status": "sorry",
                    "checksum": "a",
                },
                {
                    "name": "UALBF.Bar",
                    "file": "B.lean",
                    "status": "sorry",
                    "checksum": "b",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        with pytest.raises(SystemExit):
            verify_certificate(cert_path, manifest_path)

    def test_empty_theorems_list_passes(self, capsys):
        manifest = make_manifest([])
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "0 sorries" in captured.out

    def test_proof_file_modification_triggers_failure(self):
        """
        Verify that modifying a proof file's content triggers a verification failure.
        """
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.Foo",
                    "file": "F.lean",
                    "status": "proven",
                    "checksum": "x",
                }
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)

        # Manifest is written and verified initially
        verify_certificate(cert_path, manifest_path)

        # Now modify the physical theorem/proof file
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        file_path = os.path.join(manifest_dir, "F.lean")

        # Confirm file exists and then write modified content
        assert os.path.exists(file_path)
        with open(file_path, "wb") as f:
            f.write(b"modified theorem content")

        # Verify that checking again fails because of checksum mismatch
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_admit_tactic_triggers_failure(self):
        """
        Verify that detecting an 'admit' tactic in a proof file triggers a verification failure.
        """
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.AdmitProof",
                    "file": "A.lean",
                    "status": "proven",
                    "checksum": "x",
                }
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        file_path = os.path.join(manifest_dir, "A.lean")

        assert os.path.exists(file_path)
        with open(file_path, "wb") as f:
            f.write(b"theorem foo : True := by\n  admit\n")

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0


class TestSidecarLogVerification:
    def test_sidecar_log_digest_verification_pass(self, tmp_path):
        sidecar_file = tmp_path / "overflow_sidecar.log"
        sidecar_content = (
            json.dumps({"event": "overflow", "p": "3", "pow": 2})
            + "\n"
            + json.dumps({"event": "overflow", "p": "5", "pow": 4})
            + "\n"
        ).encode("utf-8")
        sidecar_file.write_bytes(sidecar_content)
        sidecar_digest = hashlib.sha256(sidecar_content).hexdigest()

        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"]["sidecar_hash"] = sidecar_digest
        cert_path, manifest_path = write_files(manifest, cert)

        from verify_cert import verify_sidecar_file

        with open(cert_path, "r", encoding="utf-8") as f:
            loaded_cert = json.load(f)

        # Re-verify sidecar file directly
        verify_sidecar_file(loaded_cert, str(sidecar_file))

    def test_sidecar_log_digest_mismatch_fails(self, tmp_path):
        sidecar_file = tmp_path / "overflow_sidecar.log"
        sidecar_content = (
            json.dumps({"event": "overflow", "p": "3", "pow": 2}) + "\n"
        ).encode("utf-8")
        sidecar_file.write_bytes(sidecar_content)

        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"]["sidecar_hash"] = "0" * 64
        cert_path, manifest_path = write_files(manifest, cert)

        from verify_cert import verify_sidecar_file

        with open(cert_path, "r", encoding="utf-8") as f:
            loaded_cert = json.load(f)

        with pytest.raises(SystemExit) as exc_info:
            verify_sidecar_file(loaded_cert, str(sidecar_file))
        assert exc_info.value.code != 0

    def test_legacy_csv_sidecar_format_fails(self, tmp_path):
        from verify_cert import verify_sidecar_file

        sidecar_file = tmp_path / "overflow_sidecar_legacy.log"
        legacy_content = b"3,2\n5,4\n"
        sidecar_file.write_bytes(legacy_content)
        digest = hashlib.sha256(legacy_content).hexdigest()

        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"]["sidecar_hash"] = digest
        cert_path, manifest_path = write_files(manifest, cert)

        with open(cert_path, "r", encoding="utf-8") as f:
            loaded_cert = json.load(f)

        with pytest.raises(SystemExit) as exc_info:
            verify_sidecar_file(loaded_cert, str(sidecar_file))
        assert exc_info.value.code != 0

    def test_sidecar_schema_validation_malformed_json(self, tmp_path):
        from verify_cert import verify_sidecar_file

        for bad_content in [
            b"{bad json}\n",
            b'{"event": "overflow", "p": "3", "pow": 2}\nnot json\n',
            b'["not an object"]\n',
        ]:
            sidecar_file = tmp_path / "overflow_sidecar_bad.log"
            sidecar_file.write_bytes(bad_content)
            digest = hashlib.sha256(bad_content).hexdigest()

            manifest = make_manifest()
            cert = build_cert("placeholder")
            cert["telemetry"]["sidecar_hash"] = digest
            cert_path, manifest_path = write_files(manifest, cert)

            with open(cert_path, "r", encoding="utf-8") as f:
                loaded_cert = json.load(f)

            with pytest.raises(SystemExit) as exc_info:
                verify_sidecar_file(loaded_cert, str(sidecar_file))
            assert exc_info.value.code != 0

    def test_sidecar_schema_validation_missing_or_extra_keys(self, tmp_path):
        from verify_cert import verify_sidecar_file

        bad_records = [
            {"event": "overflow", "p": "3"},  # missing pow
            {"event": "overflow", "pow": 2},  # missing p
            {"p": "3", "pow": 2},  # missing event
            {"event": "overflow", "p": "3", "pow": 2, "extra": "val"},  # extra key
        ]
        for rec in bad_records:
            bad_content = (json.dumps(rec) + "\n").encode("utf-8")
            sidecar_file = tmp_path / "overflow_sidecar_bad_keys.log"
            sidecar_file.write_bytes(bad_content)
            digest = hashlib.sha256(bad_content).hexdigest()

            manifest = make_manifest()
            cert = build_cert("placeholder")
            cert["telemetry"]["sidecar_hash"] = digest
            cert_path, manifest_path = write_files(manifest, cert)

            with open(cert_path, "r", encoding="utf-8") as f:
                loaded_cert = json.load(f)

            with pytest.raises(SystemExit) as exc_info:
                verify_sidecar_file(loaded_cert, str(sidecar_file))
            assert exc_info.value.code != 0

    def test_sidecar_schema_validation_invalid_field_types(self, tmp_path):
        from verify_cert import verify_sidecar_file

        bad_records = [
            {"event": "overflow", "p": 3, "pow": 2},  # p is int instead of str
            {"event": "overflow", "p": "abc", "pow": 2},  # p non-numeric str
            {"event": "overflow", "p": "3.5", "pow": 2},  # p decimal float str
            {"event": "overflow", "p": "-3", "pow": 2},  # p negative
            {"event": "overflow", "p": "3", "pow": "2"},  # pow is str
            {"event": "overflow", "p": "3", "pow": -1},  # pow is negative
            {"event": "overflow", "p": "3", "pow": True},  # pow is bool
            {"event": "progress", "p": "3", "pow": 2},  # wrong event value
        ]
        for rec in bad_records:
            bad_content = (json.dumps(rec) + "\n").encode("utf-8")
            sidecar_file = tmp_path / "overflow_sidecar_bad_type.log"
            sidecar_file.write_bytes(bad_content)
            digest = hashlib.sha256(bad_content).hexdigest()

            manifest = make_manifest()
            cert = build_cert("placeholder")
            cert["telemetry"]["sidecar_hash"] = digest
            cert_path, manifest_path = write_files(manifest, cert)

            with open(cert_path, "r", encoding="utf-8") as f:
                loaded_cert = json.load(f)

            with pytest.raises(SystemExit) as exc_info:
                verify_sidecar_file(loaded_cert, str(sidecar_file))
            assert exc_info.value.code != 0

    def test_sidecar_schema_validation_blank_lines_and_whitespace(self, tmp_path):
        from verify_cert import verify_sidecar_file

        rec1 = json.dumps({"event": "overflow", "p": "3", "pow": 2})
        rec2 = json.dumps({"event": "overflow", "p": "5", "pow": 4})
        valid_content = f"\n\n  {rec1}  \n{rec2}\n\n  \n".encode("utf-8")
        sidecar_file = tmp_path / "overflow_sidecar_valid.log"
        sidecar_file.write_bytes(valid_content)
        digest = hashlib.sha256(valid_content).hexdigest()

        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"]["sidecar_hash"] = digest
        cert_path, manifest_path = write_files(manifest, cert)

        with open(cert_path, "r", encoding="utf-8") as f:
            loaded_cert = json.load(f)

        # Should pass without SystemExit
        verify_sidecar_file(loaded_cert, str(sidecar_file))


# ---------------------------------------------------------------------------
# Tests: bound output
# ---------------------------------------------------------------------------


class TestBoundOutput:
    def test_bound_printed_correctly(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", target_min_log10=35, target_max_log10=37)
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "10^35" in captured.out
        assert "10^37" in captured.out

    def test_custom_bounds_printed(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", target_min_log10=10, target_max_log10=20)
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "10^10" in captured.out
        assert "10^20" in captured.out


class TestContinuityChecker:
    def test_continuity_success(self):

        certs = [
            {"telemetry": {"target_min_log10": 30, "target_max_log10": 35}},
            {"telemetry": {"target_min_log10": 35, "target_max_log10": 40}},
            {"telemetry": {"target_min_log10": 40, "target_max_log10": 45}},
        ]
        # Should not raise
        check_continuity(certs)
        # Should be sorted
        assert certs[0]["telemetry"]["target_min_log10"] == 30
        assert certs[1]["telemetry"]["target_min_log10"] == 35
        assert certs[-1]["telemetry"]["target_min_log10"] == 40

    def test_continuity_gap_fails(self):

        certs = [
            {"telemetry": {"target_min_log10": 30, "target_max_log10": 35}},
            {"telemetry": {"target_min_log10": 36, "target_max_log10": 40}},  # GAP
            {"telemetry": {"target_min_log10": 40, "target_max_log10": 45}},
        ]
        with pytest.raises(SystemExit) as exc_info:
            check_continuity(certs)
        assert exc_info.value.code != 0

    def test_continuity_overlap_fails(self):

        certs = [
            {"telemetry": {"target_min_log10": 30, "target_max_log10": 35}},
            {"telemetry": {"target_min_log10": 34, "target_max_log10": 40}},  # OVERLAP
            {"telemetry": {"target_min_log10": 40, "target_max_log10": 45}},
        ]
        with pytest.raises(SystemExit) as exc_info:
            check_continuity(certs)
        assert exc_info.value.code != 0

    def test_continuity_out_of_order_sorts_first(self):

        certs = [
            {"telemetry": {"target_min_log10": 40, "target_max_log10": 45}},
            {"telemetry": {"target_min_log10": 30, "target_max_log10": 35}},
            {"telemetry": {"target_min_log10": 35, "target_max_log10": 40}},
        ]
        # Should not raise
        check_continuity(certs)
        assert certs[0]["telemetry"]["target_min_log10"] == 30
        assert certs[-1]["telemetry"]["target_max_log10"] == 45


class TestAggregationE2E:
    def test_aggregation_integration(self):

        tmpdir = tempfile.mkdtemp()
        cert_dir = os.path.join(tmpdir, "certs")
        os.mkdir(cert_dir)
        manifest = make_manifest()
        write_mock_manifest_files(tmpdir, manifest)

        bounds_content = b'{"dummy": "bounds"}'
        with open(os.path.join(tmpdir, "bounds_manifest.json"), "wb") as f:
            f.write(bounds_content)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()

        with open(os.path.join(tmpdir, "proof_manifest.json"), "w") as f:
            json.dump(manifest, f)

        private_key = Ed25519PrivateKey.generate()
        pub_bytes = private_key.public_key().public_bytes(
            Encoding.Raw, PublicFormat.Raw
        )
        shared_pub_hex = pub_bytes.hex()

        trace_dir = os.path.join(tmpdir, "traces")
        os.mkdir(trace_dir)

        def write_signed_cert(idx, t_min, t_max, path_ranges):
            trace_line = (
                json.dumps(
                    {
                        "work_unit_id": idx,
                        "step_index": 0,
                        "reason": "target_bound",
                        "event_kind": "prune",
                        "verification_status": "lean: UALBF.Engine.ruleA_safe",
                        "n_l": "100",
                        "s_l": "100",
                        "factors": [3],
                    }
                )
                + "\n"
            )
            trace_path = os.path.join(trace_dir, f"trace_{idx}.jsonl")
            with open(trace_path, "w", encoding="utf-8") as tf:
                tf.write(trace_line)
            trace_hash = hashlib.sha256(trace_line.encode("utf-8")).hexdigest()

            cert = build_cert(
                manifest["bounds_manifest_hash"],
                target_min_log10=t_min,
                target_max_log10=t_max,
                path_ranges=path_ranges,
            )
            cert["telemetry"]["trace_hash"] = trace_hash

            manifest_content = json.dumps(manifest)
            manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
            cert["manifest_hash"] = manifest_hash

            tel = cert["telemetry"]
            map_obj = {
                "manifest_hash": manifest_hash,
                "verified_logic_hash": cert["verified_logic_hash"],
                "total_branches_searched": tel["total_branches_searched"],
                "target_min_log10": tel["target_min_log10"],
                "target_max_log10": tel["target_max_log10"],
                "trace_hash": tel.get("trace_hash", ""),
                "factorization_depth": tel.get("factorization_depth", 0),
            }
            if "path_ranges" in tel:
                map_obj["path_ranges"] = tel["path_ranges"]
            elif "inner_paths" in tel:
                map_obj["path_ranges"] = tel["inner_paths"]
            payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
            sig = private_key.sign(payload.encode("utf-8"))
            cert["signature"] = sig.hex()
            cert["public_key"] = shared_pub_hex

            with open(os.path.join(cert_dir, f"cert_{idx}.json"), "w") as f:
                json.dump(cert, f)

        # Write contiguous sequence OUT OF ORDER
        write_signed_cert(1, 35, 40, [{"start_bound": [2], "end_bound": [2, 3]}])
        write_signed_cert(2, 30, 35, [{"start_bound": [], "end_bound": [2]}])
        write_signed_cert(3, 40, 45, [{"start_bound": [2, 3], "end_bound": []}])

        script_path = os.path.abspath(
            os.path.join(os.path.dirname(__file__), "..", "verify_cert.py")
        )
        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = shared_pub_hex

        res = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                os.path.join(tmpdir, "proof_manifest.json"),
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res.returncode == 0

        with open(os.path.join(tmpdir, "meta_certificate.json"), "r") as f:
            meta = json.load(f)

        assert meta["telemetry"]["target_min_log10"] == 30
        assert meta["telemetry"]["target_max_log10"] == 45

        # Verify the meta-certificate directly with verify_cert.py
        meta_file = os.path.join(tmpdir, "meta_certificate.json")
        res_meta = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                os.path.join(tmpdir, "proof_manifest.json"),
                "--trace",
                trace_dir,
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_meta.returncode == 0
        assert "=== Verifying Meta-Certificate" in res_meta.stdout
        assert "Meta-certificate signature (composite) verified." in res_meta.stdout
        assert "meta-certificate leaf trace digest(s) verified." in res_meta.stdout
        leftover_tmp = [f for f in os.listdir(tmpdir) if f.startswith("tmp_cert_")]
        assert len(leftover_tmp) == 0


class TestMetaCertificateIsolation:
    def _create_meta_cert_setup(self, tmpdir):
        cert_dir = os.path.join(tmpdir, "certs")
        os.mkdir(cert_dir)
        manifest = make_manifest()
        write_mock_manifest_files(tmpdir, manifest)

        bounds_content = b'{"dummy": "bounds"}'
        with open(os.path.join(tmpdir, "bounds_manifest.json"), "wb") as f:
            f.write(bounds_content)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()

        with open(os.path.join(tmpdir, "proof_manifest.json"), "w") as f:
            json.dump(manifest, f)

        private_key = Ed25519PrivateKey.generate()
        pub_bytes = private_key.public_key().public_bytes(
            Encoding.Raw, PublicFormat.Raw
        )
        shared_pub_hex = pub_bytes.hex()

        trace_dir = os.path.join(tmpdir, "traces")
        os.mkdir(trace_dir)

        def write_signed_cert(idx, t_min, t_max, path_ranges):
            trace_line = (
                json.dumps(
                    {
                        "work_unit_id": idx,
                        "step_index": 0,
                        "reason": "target_bound",
                        "event_kind": "prune",
                        "verification_status": "lean: UALBF.Engine.ruleA_safe",
                        "n_l": "100",
                        "s_l": "100",
                        "factors": [3],
                    }
                )
                + "\n"
            )
            trace_path = os.path.join(trace_dir, f"trace_{idx}.jsonl")
            with open(trace_path, "w", encoding="utf-8") as tf:
                tf.write(trace_line)
            trace_hash = hashlib.sha256(trace_line.encode("utf-8")).hexdigest()

            cert = build_cert(
                manifest["bounds_manifest_hash"],
                target_min_log10=t_min,
                target_max_log10=t_max,
                path_ranges=path_ranges,
            )
            cert["telemetry"]["trace_hash"] = trace_hash

            manifest_content = json.dumps(manifest)
            manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
            cert["manifest_hash"] = manifest_hash

            tel = cert["telemetry"]
            map_obj = {
                "manifest_hash": manifest_hash,
                "verified_logic_hash": cert["verified_logic_hash"],
                "total_branches_searched": tel["total_branches_searched"],
                "target_min_log10": tel["target_min_log10"],
                "target_max_log10": tel["target_max_log10"],
                "trace_hash": tel.get("trace_hash", ""),
                "factorization_depth": tel.get("factorization_depth", 0),
            }
            if "path_ranges" in tel:
                map_obj["path_ranges"] = tel["path_ranges"]
            elif "inner_paths" in tel:
                map_obj["path_ranges"] = tel["inner_paths"]
            payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
            sig = private_key.sign(payload.encode("utf-8"))
            cert["signature"] = sig.hex()
            cert["public_key"] = shared_pub_hex

            with open(os.path.join(cert_dir, f"cert_{idx}.json"), "w") as f:
                json.dump(cert, f)

        write_signed_cert(1, 30, 35, [{"start_bound": [], "end_bound": [2]}])
        write_signed_cert(2, 35, 40, [{"start_bound": [2], "end_bound": []}])

        script_path = os.path.abspath(
            os.path.join(os.path.dirname(__file__), "..", "verify_cert.py")
        )
        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = shared_pub_hex

        # Aggregate certs into meta_certificate.json
        res_agg = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                os.path.join(tmpdir, "proof_manifest.json"),
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_agg.returncode == 0
        return script_path, env

    def test_concurrent_meta_cert_verifications(self, tmp_path):
        tmpdir = str(tmp_path)
        script_path, env = self._create_meta_cert_setup(tmpdir)
        meta_file = os.path.join(tmpdir, "meta_certificate.json")
        manifest_path = os.path.join(tmpdir, "proof_manifest.json")

        def run_verifier():
            return subprocess.run(
                [
                    sys.executable,
                    script_path,
                    "--cert",
                    meta_file,
                    "--manifest",
                    manifest_path,
                    "--trace",
                    os.path.join(tmpdir, "traces"),
                    "--allow-logic-mismatch",
                ],
                cwd=tmpdir,
                capture_output=True,
                text=True,
                env=env,
            )

        with concurrent.futures.ThreadPoolExecutor(max_workers=5) as executor:
            futures = [executor.submit(run_verifier) for _ in range(5)]
            results = [f.result() for f in futures]

        for res in results:
            assert res.returncode == 0
            assert "=== Verifying Meta-Certificate" in res.stdout

        leftover_tmp = [f for f in os.listdir(tmpdir) if f.startswith("tmp_cert_")]
        assert len(leftover_tmp) == 0

    def test_meta_cert_cleanup_on_verification_failure(self, tmp_path):
        tmpdir = str(tmp_path)
        script_path, env = self._create_meta_cert_setup(tmpdir)
        meta_file = os.path.join(tmpdir, "meta_certificate.json")
        manifest_path = os.path.join(tmpdir, "proof_manifest.json")

        # Corrupt node cert signature inside meta_certificate.json
        with open(meta_file, "r") as f:
            meta = json.load(f)
        meta["node_certificates"][0]["signature"] = "0" * 64
        with open(meta_file, "w") as f:
            json.dump(meta, f)

        res = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                manifest_path,
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res.returncode != 0
        leftover_tmp = [f for f in os.listdir(tmpdir) if f.startswith("tmp_cert_")]
        assert len(leftover_tmp) == 0


class TestManifestSecurityValidation:
    def test_missing_manifest_raises_error(self, tmp_path):
        """If manifest file is missing, validation raises error."""
        manifest = make_manifest()
        cert = build_cert("dummy_manifest_hash")
        cert_path, manifest_path = write_files(manifest, cert)

        # Set environment variable to a non-existent file
        os.environ["UALBF_PROOF_MANIFEST"] = os.path.join(
            str(tmp_path), "non_existent_manifest.json"
        )
        try:
            with pytest.raises(CertificateValidationError) as exc_info:
                load_and_validate_cert(cert_path)
            err_msg = str(exc_info.value)
            assert "Failed to retrieve runtime manifest" in err_msg
        finally:
            os.environ.pop("UALBF_PROOF_MANIFEST", None)

    def test_manifest_hash_mismatch_raises_error(self, tmp_path):
        """If manifest hash is mismatched, validation raises error."""
        manifest = make_manifest()
        cert = build_cert("dummy_manifest_hash")
        cert_path, manifest_path = write_files(manifest, cert)

        # Tamper with manifest file content so its hash changes
        with open(manifest_path, "w") as f:
            f.write(
                json.dumps(
                    {
                        "theorems": [],
                        "proof_files": [],
                        "bounds_manifest_hash": "dummy",
                    }
                )
            )

        os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
        try:
            with pytest.raises(CertificateValidationError) as exc_info:
                load_and_validate_cert(cert_path)
            assert "Manifest hash mismatch" in str(exc_info.value)
        finally:
            os.environ.pop("UALBF_PROOF_MANIFEST", None)


class TestConditionalCertificates:
    def test_conditional_cert_success(self, tmp_path):
        """A certificate with conditional metadata verifies successfully."""
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()

        cert = build_cert(manifest_hash)
        cert["is_conditional"] = True
        cert["conjecture"] = {
            "conditional": True,
            "conjecture_name": "ABC Conjecture",
            "conjectural_max_log10_ceiling": 30,
        }

        # We need to manually format the payload for signing inside the test
        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel.get("trace_hash", ""),
            "factorization_depth": tel.get("factorization_depth", 0),
            "is_conditional": True,
            "conjecture_name": "ABC Conjecture",
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        elif "inner_paths" in tel:
            map_obj["path_ranges"] = tel["inner_paths"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

        cert_path = os.path.join(str(tmp_path), "formal_certificate.json")
        manifest_path = os.path.join(str(tmp_path), "proof_manifest.json")
        with open(cert_path, "w") as f:
            json.dump(cert, f)
        with open(manifest_path, "w") as f:
            f.write(manifest_content)

        os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
        try:
            # Should not raise any error
            meta = load_and_validate_cert(cert_path)
            assert meta["is_conditional"] is True
            assert meta["conjecture"]["conjecture_name"] == "ABC Conjecture"
        finally:
            os.environ.pop("UALBF_PROOF_MANIFEST", None)

    def test_verify_conditional_cert_prints_warning(self, tmp_path, capsys):
        """Verifying a conditional certificate prints a prominent warning message."""
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()

        cert = build_cert(manifest_hash)
        cert["is_conditional"] = True
        cert["conjecture"] = {
            "conditional": True,
            "conjecture_name": "ABC Conjecture",
            "conjectural_max_log10_ceiling": 30,
        }

        # We need to manually format the payload for signing inside the test
        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel.get("trace_hash", ""),
            "factorization_depth": tel.get("factorization_depth", 0),
            "is_conditional": True,
            "conjecture_name": "ABC Conjecture",
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        elif "inner_paths" in tel:
            map_obj["path_ranges"] = tel["inner_paths"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex

        cert_path = os.path.join(str(tmp_path), "formal_certificate.json")
        manifest_path = os.path.join(str(tmp_path), "proof_manifest.json")
        bounds_path = os.path.join(str(tmp_path), "bounds_manifest.json")
        with open(cert_path, "w") as f:
            json.dump(cert, f)
        with open(manifest_path, "w") as f:
            f.write(manifest_content)
        with open(bounds_path, "wb") as f:
            f.write(b'{"dummy": "bounds"}')

        manifest["bounds_manifest_hash"] = hashlib.sha256(
            b'{"dummy": "bounds"}'
        ).hexdigest()
        with open(manifest_path, "w") as f:
            f.write(json.dumps(manifest))

        # Re-sign with correct manifest hash
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        cert["manifest_hash"] = manifest_hash
        map_obj["manifest_hash"] = manifest_hash
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        elif "inner_paths" in tel:
            map_obj["path_ranges"] = tel["inner_paths"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        with open(cert_path, "w") as f:
            json.dump(cert, f)

        os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
        try:
            verify_certificate(cert_path, manifest_path)
            captured = capsys.readouterr()
            assert (
                "WARNING: THIS CERTIFICATE WAS GENERATED IN CONJECTURAL MODE!"
                in captured.out
            )
            assert "ABC Conjecture" in captured.out
        finally:
            os.environ.pop("UALBF_PROOF_MANIFEST", None)


class TestPathContinuityValidation:
    def test_missing_path_ranges_field_fails(self, tmp_path):
        """If path_ranges is missing from telemetry, verification fails."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        # Explicitly remove path_ranges from telemetry
        del cert["telemetry"]["path_ranges"]

        cert_path, manifest_path = write_files(manifest, cert)

        # When running the verification, it should fail due to missing path_ranges
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
            verify_telemetry_paths([cert])
        assert exc_info.value.code != 0

    def test_path_ranges_gap_fails_and_writes_recovery(self, tmp_path, monkeypatch):
        """If there is a gap in path ranges, verification fails and writes recovery file."""
        manifest = make_manifest()

        # Create a gap: [] to [2], then [3] to [] (missing [2] to [3])
        path_ranges = [
            {"start_bound": [], "end_bound": [2]},
            {"start_bound": [3], "end_bound": []},
        ]
        cert = build_cert("placeholder", path_ranges=path_ranges)
        cert_path, manifest_path = write_files(manifest, cert)

        # Change directory to tmp_path so the recovery file is written there
        monkeypatch.chdir(tmp_path)

        recovery_file = os.path.join(str(tmp_path), "recovery_work_units.json")
        if os.path.exists(recovery_file):
            os.remove(recovery_file)

        from verify_cert import verify_telemetry_paths

        with pytest.raises(SystemExit) as exc_info:
            # We want to run the verify_telemetry_paths call
            verify_telemetry_paths([cert])
        assert exc_info.value.code != 0

        # Verify recovery file exists and contains the correct gap: start [2] -> end [3]
        assert os.path.exists(recovery_file)
        with open(recovery_file, "r") as f:
            gaps = json.load(f)
        assert len(gaps) == 1
        assert gaps[0]["start_bound"] == [2]
        assert gaps[0]["end_bound"] == [3]

    def test_path_ranges_multiple_gaps(self, tmp_path, monkeypatch):
        """Test detection of multiple gaps in the path chain."""
        # [2] to [3] is missing, [4] to [] is missing
        path_ranges = [
            {"start_bound": [], "end_bound": [2]},
            {"start_bound": [3], "end_bound": [4]},
        ]
        cert = build_cert("placeholder", path_ranges=path_ranges)
        monkeypatch.chdir(tmp_path)

        recovery_file = os.path.join(str(tmp_path), "recovery_work_units.json")
        if os.path.exists(recovery_file):
            os.remove(recovery_file)

        from verify_cert import verify_telemetry_paths

        with pytest.raises(SystemExit):
            verify_telemetry_paths([cert])

        assert os.path.exists(recovery_file)
        with open(recovery_file, "r") as f:
            gaps = json.load(f)
        assert len(gaps) == 2
        assert gaps[0]["start_bound"] == [2]
        assert gaps[0]["end_bound"] == [3]
        assert gaps[1]["start_bound"] == [4]
        assert gaps[1]["end_bound"] == []

    def test_path_ranges_performance_10k(self):
        """Verify processing of 10,000 path ranges is fast (under 2 seconds)."""
        import time

        # Generate 10,000 contiguous path ranges
        # [ [], [1] ], [ [1], [2] ], ..., [ [9999], [] ]
        path_ranges = []
        path_ranges.append({"start_bound": [], "end_bound": [1]})
        for i in range(1, 9999):
            path_ranges.append({"start_bound": [i], "end_bound": [i + 1]})
        path_ranges.append({"start_bound": [9999], "end_bound": []})

        import verification_lib  # type: ignore

        path_ranges_json = json.dumps(path_ranges)

        start_time = time.time()
        result_json = verification_lib.check_path_continuity(path_ranges_json)
        end_time = time.time()

        duration = end_time - start_time
        assert duration < 2.0

        result = json.loads(result_json)
        assert result["is_continuous"] is True
        assert len(result["gaps"]) == 0


class TestDirectMappingAndSchemaEnforcement:
    def test_null_byte_injection(self):
        """No certificate content preceding a null-byte can be parsed separately; fails immediately."""
        import verification_lib  # type: ignore

        raw_json_with_null = '{"manifest_hash": "abc", "\0": "tampered"}'
        with pytest.raises(ValueError, match="Null byte detected"):
            verification_lib.validate_certificate(raw_json_with_null)

    def test_tampered_path_ranges(self, tmp_path):
        """Certificates with modified search space boundaries or path ranges fail signature verification."""
        manifest = make_manifest()
        write_mock_manifest_files(str(tmp_path), manifest)
        bounds_content = b'{"dummy": "bounds"}'
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()

        # Write manifest file to disk
        manifest_path = os.path.join(str(tmp_path), "manifest.json")
        with open(manifest_path, "w") as f:
            f.write(manifest_content)

        # Build cert with path ranges
        cert = build_cert(
            manifest_hash, path_ranges=[{"start_bound": [1], "end_bound": [2]}]
        )
        cert["manifest_hash"] = manifest_hash

        # Sign it
        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel.get("trace_hash", ""),
            "factorization_depth": tel.get("factorization_depth", 0),
            "path_ranges": tel["path_ranges"],
        }
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

        # Check it passes first
        import verification_lib  # type: ignore

        os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
        res = verification_lib.validate_certificate(json.dumps(cert))
        assert isinstance(res, dict)

        # Tamper with path ranges
        cert["telemetry"]["path_ranges"] = [{"start_bound": [1], "end_bound": [3]}]
        with pytest.raises(Exception, match="Invalid cryptographic signature"):
            verification_lib.validate_certificate(json.dumps(cert))

    def test_telemetry_integer_overflow(self, tmp_path):
        """Certificates with telemetry integer values exceeding maximum representation limits are rejected."""
        manifest = make_manifest()
        write_mock_manifest_files(str(tmp_path), manifest)
        bounds_content = b'{"dummy": "bounds"}'
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()

        # Write manifest file to disk
        manifest_path = os.path.join(str(tmp_path), "manifest.json")
        with open(manifest_path, "w") as f:
            f.write(manifest_content)

        cert = build_cert(manifest_hash)
        cert["manifest_hash"] = manifest_hash

        # Insert overflowing integer in telemetry
        cert["telemetry"][
            "total_branches_searched"
        ] = 18446744073709551616  # 2^64 (exceeds u64 limit)

        # Resign with overflowed value
        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel.get("trace_hash", ""),
            "factorization_depth": tel.get("factorization_depth", 0),
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex

        import verification_lib  # type: ignore

        os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
        with pytest.raises(
            ValueError,
            match="Telemetry validation failed: Telemetry number .* exceeds 64-bit integer limits",
        ):
            verification_lib.validate_certificate(json.dumps(cert))

    def test_direct_pyobject_return(self, tmp_path):
        """The verification engine successfully transfers the validated certificate data to Python directly as a native dictionary without invoking a secondary JSON string parser."""
        manifest = make_manifest()
        write_mock_manifest_files(str(tmp_path), manifest)
        bounds_content = b'{"dummy": "bounds"}'
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()

        # Write manifest file to disk
        manifest_path = os.path.join(str(tmp_path), "manifest.json")
        with open(manifest_path, "w") as f:
            f.write(manifest_content)

        cert = build_cert(manifest_hash)
        cert["manifest_hash"] = manifest_hash

        # Re-sign
        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel.get("trace_hash", ""),
            "factorization_depth": tel.get("factorization_depth", 0),
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

        os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
        cert_path = os.path.join(str(tmp_path), "cert.json")
        with open(cert_path, "w") as f:
            json.dump(cert, f)

        res = cert_util.load_and_validate_cert(cert_path)
        assert isinstance(res, dict)
        assert res["manifest_hash"] == manifest_hash


def test_post_execution_schmidt_bound_lattice_certification(tmp_path):
    """
    Test Post-Execution Schmidt-Bound Lattice Certification.
    Verify:
    1. Valid lattice witness successfully passes offline verification.
    2. Non-unimodular transformation matrix is rejected with exit(1).
    3. Invalid Schmidt bound is rejected with exit(1).
    4. Out-of-bounds epsilon is rejected with exit(1).
    """
    import os
    import json
    import pytest
    from verify_cert import verify_certificate

    # 1. Create a mock bounds manifest with target_min_log10 = 37 and tolerance = 1e-9
    bounds_manifest = {
        "search_bounds": {"target_min_log10": {"value": 37, "is_axiomatic": False}},
        "lattice_precision_tolerance": 1e-9,
    }
    bounds_content = json.dumps(bounds_manifest).encode("utf-8")
    bounds_hash = hashlib.sha256(bounds_content).hexdigest()
    bounds_path = os.path.join(str(tmp_path), "bounds_manifest.json")
    with open(bounds_path, "wb") as f:
        f.write(bounds_content)

    # 2. Create a mock manifest containing bounds_manifest_hash
    manifest = make_manifest()
    manifest["bounds_manifest_hash"] = bounds_hash
    manifest_content = json.dumps(manifest)
    manifest_path = os.path.join(str(tmp_path), "proof_manifest.json")
    with open(manifest_path, "w") as f:
        f.write(manifest_content)

    # Re-sign helper to build valid certified payload
    def build_signed_cert_with_witnesses(witnesses):
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        cert = build_cert(manifest_hash)
        cert["manifest_hash"] = manifest_hash
        cert["lattice_witnesses"] = witnesses

        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 37),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel.get("trace_hash", ""),
            "factorization_depth": tel.get("factorization_depth", 0),
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        return cert

    # Construct a mathematically valid witness (fully LLL-reduced and satisfying Schmidt bound):
    # Let m = 2 (dim = 3).
    # w = [80, 130], t = 150.
    # B_init = [[1, 0, 80], [0, 1, 130], [0, 0, -150]]
    # Let U be: [[-3, 3, 1], [4, 1, 3], [-2, 0, -1]]
    # B_reduced = U * B_init = [[-3, 3, 0], [4, 1, 0], [-2, 0, -10]]
    # b0 = [-3, 3, 0]
    # norm(b0)^2 = 18
    # diff = 18 / 4 - 2 = 4.5 - 2 = 2.5
    # epsilon = 1e-15, dim = 3 (m = 2)
    # r = 1.5 + 1e9 * 1e-15 = 1.500001
    # r_sq = 2.250003000001
    # diff = 2.5 >= 2.250003000001, so diff is valid!
    valid_witnesses = [
        {
            "dimension": 3,
            "w": ["80", "130"],
            "t": "150",
            "transformation_matrix": [
                ["-3", "3", "1"],
                ["4", "1", "3"],
                ["-2", "0", "-1"],
            ],
            "epsilon": 1e-15,
            "target_log": 0.1,
        }
    ]

    # Case 1: Valid witnesses pass
    cert_valid = build_signed_cert_with_witnesses(valid_witnesses)
    cert_valid_path = os.path.join(str(tmp_path), "cert_valid.json")
    with open(cert_valid_path, "w") as f:
        json.dump(cert_valid, f)

    os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
    verify_certificate(cert_valid_path, manifest_path)  # Must not exit/error!

    # Case 2: Non-unimodular transformation matrix is rejected
    non_unimodular_witnesses = [
        {
            "dimension": 3,
            "w": ["100", "200"],
            "t": "50",
            "transformation_matrix": [
                ["2", "0", "0"],  # Det of this U is 2, not 1 or -1!
                ["0", "1", "0"],
                ["0", "0", "1"],
            ],
            "epsilon": 1e-15,
            "target_log": 0.1,
        }
    ]
    cert_invalid_uni = build_signed_cert_with_witnesses(non_unimodular_witnesses)
    cert_invalid_uni_path = os.path.join(str(tmp_path), "cert_invalid_uni.json")
    with open(cert_invalid_uni_path, "w") as f:
        json.dump(cert_invalid_uni, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_invalid_uni_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 3: Invalid Schmidt bound is rejected
    # (Let's make U result in a very small shortest vector, e.g. b0 has norm 0 or diff <= r_sq)
    # Let w = [0, 0], t = 1, epsilon = 0.1 (not allowed directly but let's make diff small)
    # B_init = [[1, 0, 0], [0, 1, 0], [0, 0, -1]]
    # U = identity, so B_reduced = B_init, b0 = [1, 0, 0] -> norm(b0)^2 = 1.
    # diff = 1/4 - 2 = -1.75 <= 0, which is invalid!
    invalid_bound_witnesses = [
        {
            "dimension": 3,
            "w": ["0", "0"],
            "t": "1",
            "transformation_matrix": [
                ["1", "0", "0"],
                ["0", "1", "0"],
                ["0", "0", "1"],
            ],
            "epsilon": 1e-15,
            "target_log": 0.1,
        }
    ]
    cert_invalid_bound = build_signed_cert_with_witnesses(invalid_bound_witnesses)
    cert_invalid_bound_path = os.path.join(str(tmp_path), "cert_invalid_bound.json")
    with open(cert_invalid_bound_path, "w") as f:
        json.dump(cert_invalid_bound, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_invalid_bound_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 4: Out-of-bounds epsilon is rejected
    out_of_bounds_epsilon_witnesses = [
        {
            "dimension": 3,
            "w": ["100", "200"],
            "t": "50",
            "transformation_matrix": [
                ["1", "0", "0"],
                ["0", "1", "0"],
                ["0", "0", "1"],
            ],
            "epsilon": 0.5,  # Exceeds epsilon_manifest (~0.0) massively!
            "target_log": 0.1,
        }
    ]
    cert_invalid_eps = build_signed_cert_with_witnesses(out_of_bounds_epsilon_witnesses)
    cert_invalid_eps_path = os.path.join(str(tmp_path), "cert_invalid_eps.json")
    with open(cert_invalid_eps_path, "w") as f:
        json.dump(cert_invalid_eps, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_invalid_eps_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 5: Borderline Schmidt bound within tolerance but strictly below exact radius is rejected
    # (Shows zero-tolerance exact rational verification)
    # dim = 3, m = 2. We set shortest_sq_norm = 17, so diff = 17/4 - 2 = 2.25.
    # We choose epsilon = 3.3333333333333335e-20.
    # Then r_exact = 1.5 + 10^9 * epsilon = 1.5000000000333333
    # r_sq_exact = 2.250000000100000000001111111... > 2.25
    # The true difference is r_sq_exact - diff_exact ≈ 1e-10 < tolerance (1e-9).
    # This borderline case must be rejected.
    borderline_witnesses = [
        {
            "dimension": 3,
            "w": ["4", "0"],
            "t": "1",
            "transformation_matrix": [
                ["1", "0", "0"],
                ["0", "1", "0"],
                ["0", "0", "1"],
            ],
            "epsilon": 3.3333333333333335e-20,
            "target_log": 0.1,
        }
    ]
    cert_borderline = build_signed_cert_with_witnesses(borderline_witnesses)
    cert_borderline_path = os.path.join(str(tmp_path), "cert_borderline.json")
    with open(cert_borderline_path, "w") as f:
        json.dump(cert_borderline, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_borderline_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 6: Basis is not size-reduced is rejected
    non_sizered_witnesses = [
        {
            "dimension": 3,
            "w": ["100", "200"],
            "t": "50",
            "transformation_matrix": [
                ["1", "0", "0"],
                ["0", "1", "0"],
                ["0", "0", "1"],
            ],
            "epsilon": 1e-15,
            "target_log": 0.1,
        }
    ]
    cert_non_sizered = build_signed_cert_with_witnesses(non_sizered_witnesses)
    cert_non_sizered_path = os.path.join(str(tmp_path), "cert_non_sizered.json")
    with open(cert_non_sizered_path, "w") as f:
        json.dump(cert_non_sizered, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_non_sizered_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 7: Basis size-reduced but violates Lovasz condition is rejected
    non_lovasz_witnesses = [
        {
            "dimension": 3,
            "w": ["4", "0"],
            "t": "2",
            "transformation_matrix": [
                ["1", "0", "0"],
                ["0", "1", "0"],
                ["0", "0", "1"],
            ],
            "epsilon": 1e-15,
            "target_log": 0.1,
        }
    ]
    cert_non_lovasz = build_signed_cert_with_witnesses(non_lovasz_witnesses)
    cert_non_lovasz_path = os.path.join(str(tmp_path), "cert_non_lovasz.json")
    with open(cert_non_lovasz_path, "w") as f:
        json.dump(cert_non_lovasz, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_non_lovasz_path, manifest_path)
    assert excinfo.value.code == 1


from verify_cert import verify_trace_file


class TestGraphTopologyVerification:
    def test_well_formed_cdg_record_is_rejected(self, tmp_path):
        """The CDG forced cascade is unsound (#566), so even a well-formed record fails."""
        trace_path = os.path.join(tmp_path, "trace.jsonl")
        topology_manifest = {
            "adjacency": [[1], [2], []],
            "scc_map": [0, 1, 2],
            "scc_components": [[0], [1], [2]],
            "forced_candidates": [[1], [2], []],
        }
        reachable_paths = [[0, 1, 2]]
        record = {
            "reason": "cdg_forced_cascade",
            "verification_status": "formally verified (graph topology audited)",
            "topology_manifest": topology_manifest,
            "reachable_paths": reachable_paths,
            "n_l": "1",
            "s_l": "1",
            "factors": [],
        }
        trace_content = json.dumps(record) + "\n"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(trace_content)

        trace_hash = hashlib.sha256(trace_content.encode("utf-8")).hexdigest()
        cert = {"telemetry": {"trace_hash": trace_hash}}

        with pytest.raises(SystemExit) as excinfo:
            verify_trace_file(cert, trace_path)
        assert excinfo.value.code == 1

    def test_missing_topology_manifest_fails(self, tmp_path):
        trace_path = os.path.join(tmp_path, "trace.jsonl")
        record = {
            "reason": "cdg_forced_cascade",
            "verification_status": "formally verified",
            "n_l": "1",
            "s_l": "1",
            "factors": [],
        }
        trace_content = json.dumps(record) + "\n"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(trace_content)

        trace_hash = hashlib.sha256(trace_content.encode("utf-8")).hexdigest()
        cert = {"telemetry": {"trace_hash": trace_hash}}

        with pytest.raises(SystemExit) as excinfo:
            verify_trace_file(cert, trace_path)
        assert excinfo.value.code == 1

    def test_invalid_neighbor_out_of_bounds_fails(self, tmp_path):
        trace_path = os.path.join(tmp_path, "trace.jsonl")
        topology_manifest = {
            "adjacency": [[99]],  # 99 is out of bounds
            "scc_map": [0],
            "scc_components": [[0]],
            "forced_candidates": [[99]],
        }
        record = {
            "reason": "cdg_forced_cascade",
            "verification_status": "formally verified",
            "topology_manifest": topology_manifest,
            "reachable_paths": [[0]],
            "n_l": "1",
            "s_l": "1",
            "factors": [],
        }
        trace_content = json.dumps(record) + "\n"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(trace_content)

        trace_hash = hashlib.sha256(trace_content.encode("utf-8")).hexdigest()
        cert = {"telemetry": {"trace_hash": trace_hash}}

        with pytest.raises(SystemExit) as excinfo:
            verify_trace_file(cert, trace_path)
        assert excinfo.value.code == 1

    def test_scc_mismatch_fails(self, tmp_path):
        trace_path = os.path.join(tmp_path, "trace.jsonl")
        topology_manifest = {
            "adjacency": [[1], []],
            "scc_map": [
                0,
                0,
            ],  # node 1 mapped to scc 0, but missing from scc_components[0]
            "scc_components": [[0], [1]],
            "forced_candidates": [[1], []],
        }
        record = {
            "reason": "cdg_forced_cascade",
            "verification_status": "formally verified",
            "topology_manifest": topology_manifest,
            "reachable_paths": [[0, 1]],
            "n_l": "1",
            "s_l": "1",
            "factors": [],
        }
        trace_content = json.dumps(record) + "\n"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(trace_content)

        trace_hash = hashlib.sha256(trace_content.encode("utf-8")).hexdigest()
        cert = {"telemetry": {"trace_hash": trace_hash}}

        with pytest.raises(SystemExit) as excinfo:
            verify_trace_file(cert, trace_path)
        assert excinfo.value.code == 1

    def test_unreachable_path_step_fails(self, tmp_path):
        trace_path = os.path.join(tmp_path, "trace.jsonl")
        topology_manifest = {
            "adjacency": [[], []],  # no edges
            "scc_map": [0, 1],
            "scc_components": [[0], [1]],
            "forced_candidates": [[], []],
        }
        # Path claims 0 -> 1, but 0 -> 1 is NOT reachable
        reachable_paths = [[0, 1]]
        record = {
            "reason": "cdg_forced_cascade",
            "verification_status": "formally verified",
            "topology_manifest": topology_manifest,
            "reachable_paths": reachable_paths,
            "n_l": "1",
            "s_l": "1",
            "factors": [],
        }
        trace_content = json.dumps(record) + "\n"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(trace_content)

        trace_hash = hashlib.sha256(trace_content.encode("utf-8")).hexdigest()
        cert = {"telemetry": {"trace_hash": trace_hash}}

        with pytest.raises(SystemExit) as excinfo:
            verify_trace_file(cert, trace_path)
        assert excinfo.value.code == 1


def test_compositeness_witness_certification(tmp_path):
    """
    Test Compositeness Witness Certification for Candidates under 2^64.
    Verify:
    1. Valid divisor witness passes verification.
    2. Valid Miller-Rabin witness passes verification.
    3. Invalid divisor witness is rejected with exit(1).
    4. Invalid Miller-Rabin witness is rejected with exit(1).
    5. Out-of-bounds candidate is rejected with exit(1).
    6. Unknown witness_type is rejected with exit(1).
    """
    from verify_cert import verify_certificate

    bounds_manifest = {
        "search_bounds": {"target_min_log10": {"value": 35, "is_axiomatic": False}}
    }
    bounds_content = json.dumps(bounds_manifest).encode("utf-8")
    bounds_hash = hashlib.sha256(bounds_content).hexdigest()
    bounds_path = os.path.join(str(tmp_path), "bounds_manifest.json")
    with open(bounds_path, "wb") as f:
        f.write(bounds_content)

    manifest = make_manifest()
    manifest["bounds_manifest_hash"] = bounds_hash
    manifest_content = json.dumps(manifest)
    manifest_path = os.path.join(str(tmp_path), "proof_manifest.json")
    with open(manifest_path, "w") as f:
        f.write(manifest_content)

    def build_signed_cert_with_comp_witnesses(witnesses):
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        cert = build_cert(manifest_hash)
        cert["manifest_hash"] = manifest_hash
        cert["compositeness_witnesses"] = witnesses

        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel.get("trace_hash", ""),
            "factorization_depth": tel.get("factorization_depth", 0),
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        return cert

    # Case 1: Valid divisor and Miller-Rabin witnesses pass
    valid_witnesses = [
        {"candidate": 100, "witness_type": "divisor", "witness": 2},
        {"candidate": 1681, "witness_type": "miller_rabin", "witness": 3},
    ]
    cert_valid = build_signed_cert_with_comp_witnesses(valid_witnesses)
    cert_valid_path = os.path.join(str(tmp_path), "cert_valid_comp.json")
    with open(cert_valid_path, "w") as f:
        json.dump(cert_valid, f)

    os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
    verify_certificate(cert_valid_path, manifest_path)  # Must pass without error

    # Case 2: Invalid divisor witness (3 does not divide 100) is rejected
    invalid_div_witnesses = [
        {"candidate": 100, "witness_type": "divisor", "witness": 3}
    ]
    cert_invalid_div = build_signed_cert_with_comp_witnesses(invalid_div_witnesses)
    cert_invalid_div_path = os.path.join(str(tmp_path), "cert_invalid_div.json")
    with open(cert_invalid_div_path, "w") as f:
        json.dump(cert_invalid_div, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_invalid_div_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 3: Invalid Miller-Rabin witness (17 is prime, 2 is not a witness) is rejected
    invalid_mr_witnesses = [
        {"candidate": 17, "witness_type": "miller_rabin", "witness": 2}
    ]
    cert_invalid_mr = build_signed_cert_with_comp_witnesses(invalid_mr_witnesses)
    cert_invalid_mr_path = os.path.join(str(tmp_path), "cert_invalid_mr.json")
    with open(cert_invalid_mr_path, "w") as f:
        json.dump(cert_invalid_mr, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_invalid_mr_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 4: Candidate >= 2^64 is rejected
    out_of_bounds_witnesses = [
        {"candidate": 18446744073709551616, "witness_type": "divisor", "witness": 2}
    ]
    cert_oob = build_signed_cert_with_comp_witnesses(out_of_bounds_witnesses)
    cert_oob_path = os.path.join(str(tmp_path), "cert_oob.json")
    with open(cert_oob_path, "w") as f:
        json.dump(cert_oob, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_oob_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 5: Unknown witness_type is rejected
    unknown_type_witnesses = [{"candidate": 100, "witness_type": "magic", "witness": 2}]
    cert_unknown = build_signed_cert_with_comp_witnesses(unknown_type_witnesses)
    cert_unknown_path = os.path.join(str(tmp_path), "cert_unknown.json")
    with open(cert_unknown_path, "w") as f:
        json.dump(cert_unknown, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_unknown_path, manifest_path)
    assert excinfo.value.code == 1


def test_verify_gpu_witnesses_cases(tmp_path):
    """
    Validates that:
    1. Valid GPU witnesses successfully pass offline verification.
    2. Invalid GPU residue/congruence is rejected.
    3. Invalid Bloom filter index is rejected.
    """
    import os
    import json
    import struct
    import hashlib
    import pytest
    from verify_cert import verify_certificate

    # Helper to calculate hashes & indices
    def get_component_hashes(p: int, two_e: int) -> tuple[int, int]:
        data = struct.pack(">Q I", p, two_e)
        h = hashlib.sha256(data).digest()
        hash1 = struct.unpack(">Q", h[0:8])[0]
        hash2 = struct.unpack(">Q", h[8:16])[0]
        return hash1, hash2

    def ualbf_bloom_get_index(hash1: int, hash2: int, num_bits: int, i: int) -> int:
        cur = hash1 + i * hash2 + (i * (i - 1)) // 2
        max_bits = 1 if num_bits == 0 else num_bits
        return cur % max_bits

    # 1. Create a mock bounds manifest
    bounds_manifest = {
        "search_bounds": {"target_min_log10": {"value": 37, "is_axiomatic": False}},
        "lattice_precision_tolerance": 1e-9,
    }
    bounds_content = json.dumps(bounds_manifest).encode("utf-8")
    bounds_hash = hashlib.sha256(bounds_content).hexdigest()
    bounds_path = os.path.join(str(tmp_path), "bounds_manifest.json")
    with open(bounds_path, "wb") as f:
        f.write(bounds_content)

    # 2. Create a mock manifest
    manifest = make_manifest()
    manifest["bounds_manifest_hash"] = bounds_hash
    manifest_content = json.dumps(manifest)
    manifest_path = os.path.join(str(tmp_path), "proof_manifest.json")
    with open(manifest_path, "w") as f:
        f.write(manifest_content)

    # Re-sign helper to build valid certified payload
    def build_signed_cert_with_gpu_witnesses(witnesses):
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        cert = build_cert(manifest_hash)
        cert["manifest_hash"] = manifest_hash
        cert["gpu_witnesses"] = witnesses

        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 37),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel.get("trace_hash", ""),
            "factorization_depth": tel.get("factorization_depth", 0),
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        return cert

    # Component p=3, two_e=2 -> residues:
    # mod 3: 1+3+9 = 13 = 1
    # mod 5: 1+3+9 = 13 = 3
    # mod 7: 1+3+9 = 13 = 6
    # mod 11: 1+3+9 = 13 = 2
    # Not obstructed, so obstructing_modulus = 0, is_obstructed = False
    h1, h2 = get_component_hashes(3, 2)
    b_idx = [ualbf_bloom_get_index(h1, h2, 1048576, i) for i in range(4)]

    valid_gpu_witnesses = [
        {
            "p": 3,
            "two_e": 2,
            "is_obstructed": False,
            "obstructing_modulus": 0,
            "residues": [1, 3, 6, 2],
            "bloom_indices": b_idx,
        }
    ]

    # Case 1: Valid passes
    cert_valid = build_signed_cert_with_gpu_witnesses(valid_gpu_witnesses)
    cert_valid_path = os.path.join(str(tmp_path), "cert_gpu_valid.json")
    with open(cert_valid_path, "w") as f:
        json.dump(cert_valid, f)

    os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
    verify_certificate(cert_valid_path, manifest_path)

    # Case 2: Invalid residue rejected
    invalid_res_witnesses = [
        {
            "p": 3,
            "two_e": 2,
            "is_obstructed": False,
            "obstructing_modulus": 0,
            "residues": [9, 3, 6, 2],  # 9 is wrong mod 3
            "bloom_indices": b_idx,
        }
    ]
    cert_invalid_res = build_signed_cert_with_gpu_witnesses(invalid_res_witnesses)
    cert_invalid_res_path = os.path.join(str(tmp_path), "cert_gpu_invalid_res.json")
    with open(cert_invalid_res_path, "w") as f:
        json.dump(cert_invalid_res, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_invalid_res_path, manifest_path)
    assert excinfo.value.code == 1

    # Case 3: Invalid bloom index rejected
    wrong_b_idx = list(b_idx)
    wrong_b_idx[0] += 1
    invalid_idx_witnesses = [
        {
            "p": 3,
            "two_e": 2,
            "is_obstructed": False,
            "obstructing_modulus": 0,
            "residues": [1, 3, 6, 2],
            "bloom_indices": wrong_b_idx,
        }
    ]
    cert_invalid_idx = build_signed_cert_with_gpu_witnesses(invalid_idx_witnesses)
    cert_invalid_idx_path = os.path.join(str(tmp_path), "cert_gpu_invalid_idx.json")
    with open(cert_invalid_idx_path, "w") as f:
        json.dump(cert_invalid_idx, f)

    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_invalid_idx_path, manifest_path)
    assert excinfo.value.code == 1


def test_trace_canonicalization_verification(tmp_path):
    trace_path = os.path.join(tmp_path, "trace.jsonl")
    lines_out_of_order = [
        {
            "work_unit_id": 1,
            "step_index": 0,
            "reason": "target_bound",
            "event_kind": "prune",
            "verification_status": "lean: UALBF.Engine.ruleA_safe",
            "n_l": "200",
            "s_l": "100",
            "factors": [],
        },
        {
            "work_unit_id": 0,
            "step_index": 1,
            "reason": "min_factors",
            "event_kind": "prune",
            "verification_status": "lean: UALBF.Engine.prasad_sunitha_component_bound",
            "n_l": "150",
            "s_l": "100",
            "factors": [],
        },
        {
            "work_unit_id": 0,
            "step_index": 0,
            "reason": "touchard",
            "event_kind": "prune",
            "verification_status": "lean: UALBF.Engine.TouchardBridge.reachability_soundness",
            "n_l": "100",
            "s_l": "100",
            "factors": [],
        },
    ]
    uncanonical_text = "".join(json.dumps(rec) + "\n" for rec in lines_out_of_order)
    with open(trace_path, "w", encoding="utf-8") as f:
        f.write(uncanonical_text)

    lines_sorted = [
        {
            "work_unit_id": 0,
            "step_index": 0,
            "reason": "touchard",
            "event_kind": "prune",
            "verification_status": "lean: UALBF.Engine.TouchardBridge.reachability_soundness",
            "n_l": "100",
            "s_l": "100",
            "factors": [],
        },
        {
            "work_unit_id": 0,
            "step_index": 1,
            "reason": "min_factors",
            "event_kind": "prune",
            "verification_status": "lean: UALBF.Engine.prasad_sunitha_component_bound",
            "n_l": "150",
            "s_l": "100",
            "factors": [],
        },
        {
            "work_unit_id": 1,
            "step_index": 0,
            "reason": "target_bound",
            "event_kind": "prune",
            "verification_status": "lean: UALBF.Engine.ruleA_safe",
            "n_l": "200",
            "s_l": "100",
            "factors": [],
        },
    ]
    canonical_text = "".join(json.dumps(rec) + "\n" for rec in lines_sorted)
    expected_trace_hash = hashlib.sha256(canonical_text.encode("utf-8")).hexdigest()

    cert = {"telemetry": {"trace_hash": expected_trace_hash}}

    verify_trace_file(cert, trace_path)

    # Verify trace file on disk is strictly unmodified (read-only audit operation)
    with open(trace_path, "r", encoding="utf-8") as f:
        content = f.read()
    assert content == uncanonical_text


class TestPinnedTrustedKeyValidation:
    """Tests enforcing mandatory pinned trusted public key validation across all verification paths."""

    def test_unset_trusted_key_fails_closed(self, capsys):
        """When UALBF_TRUSTED_PUBLIC_KEY is unset, verification fails closed with exit code 1 and error on stderr."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        if "UALBF_TRUSTED_PUBLIC_KEY" in os.environ:
            del os.environ["UALBF_TRUSTED_PUBLIC_KEY"]

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert (
            "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set)."
            in captured.err
        )

    def test_empty_trusted_key_fails_closed(self, capsys):
        """When UALBF_TRUSTED_PUBLIC_KEY is empty, verification fails closed with exit code 1 and error on stderr."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = "   "

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert (
            "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set)."
            in captured.err
        )

    def test_mismatched_trusted_key_fails_closed(self, capsys):
        """When embedded public key does not match UALBF_TRUSTED_PUBLIC_KEY, verification fails with exit code 1."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        wrong_key = "00" * 32
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = wrong_key

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert (
            "Certificate public key does not match trusted signer key" in captured.err
            or "Certificate public key does not match trusted signer key"
            in captured.out
        )

    def test_valid_matching_trusted_key_passes(self):
        """When UALBF_TRUSTED_PUBLIC_KEY matches the embedded key, verification succeeds."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]

        verified_cert = verify_certificate(cert_path, manifest_path)
        assert verified_cert["public_key"] == cert["public_key"]


class TestMetaCertificateRecursionLimit:
    def test_meta_cert_recursion_depth_within_limit(self, tmp_path):
        manifest = make_manifest()
        leaf_cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, leaf_cert)
        pub_key = leaf_cert["public_key"]
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_key

        manifest_content = cert_util.BoundedJSONLoader().read_file_text(manifest_path)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()

        try:
            current_node = leaf_cert
            for level in range(5):
                current_node = {
                    "meta_manifest_hash": manifest_hash,
                    "aggregated_signatures": [leaf_cert["signature"]],
                    "total_nodes": 1,
                    "node_certificates": [current_node],
                    "telemetry": leaf_cert["telemetry"],
                }

            from verify_cert import verify_meta_certificate

            with mock.patch(
                "verify_cert.verify_certificate", return_value=leaf_cert
            ), mock.patch("verify_cert.verify_telemetry_paths"), mock.patch(
                "verify_cert.check_continuity"
            ):
                res = verify_meta_certificate(
                    current_node, manifest_path, current_depth=0
                )
                assert res is not None
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)

    def test_meta_cert_recursion_depth_exceeding_limit_fails(self, tmp_path):
        manifest = make_manifest()
        leaf_cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, leaf_cert)

        manifest_content = cert_util.BoundedJSONLoader().read_file_text(manifest_path)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()

        current_node = leaf_cert
        for level in range(7):
            current_node = {
                "meta_manifest_hash": manifest_hash,
                "aggregated_signatures": [leaf_cert["signature"]],
                "total_nodes": 1,
                "node_certificates": [current_node],
                "telemetry": leaf_cert["telemetry"],
            }

        from verify_cert import verify_meta_certificate

        with pytest.raises(CertificateValidationError) as exc_info:
            verify_meta_certificate(current_node, manifest_path, current_depth=0)
        assert "exceeds maximum limit of 5 levels" in str(exc_info.value)

    def test_verify_meta_certificate_delegates_envelope_failures(self, tmp_path):
        manifest = make_manifest()
        leaf_cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, leaf_cert)
        pub_key = leaf_cert["public_key"]
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_key

        # Tampered manifest hash at top-level
        current_node = {
            "meta_manifest_hash": "wrong_hash",
            "aggregated_signatures": [leaf_cert["signature"]],
            "total_nodes": 1,
            "node_certificates": [leaf_cert],
            "telemetry": leaf_cert["telemetry"],
        }

        from verify_cert import verify_meta_certificate

        try:
            with mock.patch(
                "verify_cert.verify_certificate", return_value=leaf_cert
            ), mock.patch("verify_cert.verify_telemetry_paths"), mock.patch(
                "verify_cert.check_continuity"
            ):
                with pytest.raises(
                    CertificateValidationError, match="meta_manifest_hash mismatch"
                ):
                    verify_meta_certificate(
                        current_node, manifest_path, current_depth=0
                    )
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)


import stat


class TestReadOnlyTraceVerification:
    def test_canonicalize_trace_readonly_in_memory(self, tmp_path):
        from verify_cert import canonicalize_trace

        trace_path = os.path.join(tmp_path, "readonly_trace.jsonl")

        raw_lines = [
            json.dumps(
                {
                    "work_unit_id": 2,
                    "step_index": 1,
                    "reason": "raycast",
                    "n_l": "1",
                    "s_l": "1",
                    "factors": [],
                }
            ),
            json.dumps(
                {
                    "work_unit_id": 1,
                    "step_index": 0,
                    "reason": "touchard",
                    "n_l": "1",
                    "s_l": "1",
                    "factors": [],
                }
            ),
        ]
        raw_content = "\n".join(raw_lines) + "\n"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(raw_content)

        os.chmod(trace_path, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)

        try:
            canonical = canonicalize_trace(trace_path)
            parsed = [
                json.loads(line) for line in canonical.splitlines() if line.strip()
            ]
            assert len(parsed) == 2
            assert parsed[0]["work_unit_id"] == 1
            assert parsed[1]["work_unit_id"] == 2

            with open(trace_path, "r", encoding="utf-8") as f:
                disk_content = f.read()
            assert disk_content == raw_content
        finally:
            os.chmod(trace_path, stat.S_IRUSR | stat.S_IWUSR)

    def test_verify_trace_file_on_write_protected_file(self, tmp_path):
        from verify_cert import canonicalize_trace, verify_trace_file

        trace_path = os.path.join(tmp_path, "readonly_trace.jsonl")

        raw_lines = [
            json.dumps(
                {
                    "work_unit_id": 2,
                    "step_index": 0,
                    "reason": "raycast",
                    "event_kind": "diagnostic",
                    "verification_status": "diagnostic: handed off to ray casting (non-pruning)",
                    "n_l": "1",
                    "s_l": "1",
                    "factors": [],
                }
            ),
            json.dumps(
                {
                    "work_unit_id": 1,
                    "step_index": 0,
                    "reason": "touchard",
                    "event_kind": "prune",
                    "verification_status": "lean: UALBF.Engine.TouchardBridge.reachability_soundness",
                    "n_l": "1",
                    "s_l": "1",
                    "factors": [],
                }
            ),
        ]
        raw_content = "\n".join(raw_lines) + "\n"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(raw_content)

        canonical_str = canonicalize_trace(trace_path)
        expected_hash = hashlib.sha256(canonical_str.encode("utf-8")).hexdigest()

        cert = {"telemetry": {"trace_hash": expected_hash}}

        os.chmod(trace_path, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)

        try:
            mtime_before = os.path.getmtime(trace_path)
            verify_trace_file(cert, trace_path)
            mtime_after = os.path.getmtime(trace_path)

            assert mtime_before == mtime_after

            with open(trace_path, "r", encoding="utf-8") as f:
                assert f.read() == raw_content
        finally:
            os.chmod(trace_path, stat.S_IRUSR | stat.S_IWUSR)


class TestAllowMissingSourcesOverride:
    def test_missing_proof_file_fails_without_override(self, tmp_path):
        manifest = {
            "theorems": [
                {
                    "name": "UALBF.Pure.Arithmetic.foo",
                    "file": "UALBF/Pure/MissingProof.lean",
                    "status": "proven",
                    "checksum": "abc12345",
                }
            ],
            "proof_files": [
                {
                    "file": "UALBF/Pure/MissingProof.lean",
                    "checksum": "abc12345",
                }
            ],
        }

        cert_path, manifest_path = write_files(manifest, build_cert("placeholder"))

        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        missing_file = os.path.join(manifest_dir, "UALBF/Pure/MissingProof.lean")
        if os.path.exists(missing_file):
            os.remove(missing_file)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path, allow_missing_sources=False)
        assert exc_info.value.code == 1

    def test_missing_proof_file_passes_with_allow_missing_sources_flag(
        self, tmp_path, capsys, monkeypatch
    ):
        monkeypatch.delenv("UALBF_ALLOW_MISSING_SOURCES", raising=False)
        manifest = {
            "theorems": [],
            "proof_files": [
                {
                    "file": "UALBF/Pure/MissingProof.lean",
                    "checksum": "abc12345",
                }
            ],
        }

        cert_path, manifest_path = write_files(manifest, build_cert("placeholder"))

        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        missing_file = os.path.join(manifest_dir, "UALBF/Pure/MissingProof.lean")
        if os.path.exists(missing_file):
            os.remove(missing_file)

        cert = verify_certificate(cert_path, manifest_path, allow_missing_sources=True)
        assert cert is not None

        captured = capsys.readouterr()
        assert "SOURCE-LESS VERIFICATION OVERRIDE ACTIVE" in captured.out
        assert "Physical source files are missing" in captured.out

    def test_missing_proof_file_passes_with_env_var(
        self, tmp_path, capsys, monkeypatch
    ):
        monkeypatch.setenv("UALBF_ALLOW_MISSING_SOURCES", "1")
        manifest = {
            "theorems": [],
            "proof_files": [
                {
                    "file": "UALBF/Pure/MissingProof.lean",
                    "checksum": "abc12345",
                }
            ],
        }

        cert_path, manifest_path = write_files(manifest, build_cert("placeholder"))

        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        missing_file = os.path.join(manifest_dir, "UALBF/Pure/MissingProof.lean")
        if os.path.exists(missing_file):
            os.remove(missing_file)

        cert = verify_certificate(cert_path, manifest_path)
        assert cert is not None

        captured = capsys.readouterr()
        assert "SOURCE-LESS VERIFICATION OVERRIDE ACTIVE" in captured.out


class TestLogicHashMismatch:
    def test_logic_hash_mismatch_fatal_by_default(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", verified_logic_hash="expected_hash_123")
        cert_path, manifest_path = write_files(manifest, cert)

        with mock.patch("cert_util.hash_tcb", return_value="computed_different_hash"):
            with pytest.raises(SystemExit) as exc_info:
                verify_certificate(cert_path, manifest_path)
            assert exc_info.value.code == 1

        captured = capsys.readouterr()
        assert "Manifest/Logic hash mismatch!" in captured.err

    def test_logic_hash_mismatch_allowed_via_cli_flag(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", verified_logic_hash="expected_hash_123")
        cert_path, manifest_path = write_files(manifest, cert)

        with mock.patch("cert_util.hash_tcb", return_value="computed_different_hash"):
            verify_certificate(cert_path, manifest_path, allow_logic_mismatch=True)

        captured = capsys.readouterr()
        assert "WARNING: Manifest/Logic hash mismatch!" in captured.out

    def test_logic_hash_mismatch_allowed_via_env_var(self, monkeypatch, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", verified_logic_hash="expected_hash_123")
        cert_path, manifest_path = write_files(manifest, cert)

        monkeypatch.setenv("UALBF_ALLOW_LOGIC_MISMATCH", "1")
        with mock.patch("cert_util.hash_tcb", return_value="computed_different_hash"):
            verify_certificate(cert_path, manifest_path)

        captured = capsys.readouterr()
        assert "WARNING: Manifest/Logic hash mismatch!" in captured.out


class TestMathInterruptionsZeroEnforcement:
    def test_verify_certificate_rejects_non_zero_math_interruptions(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"]["math_interruptions"] = 1
        cert_path, manifest_path = write_files(manifest, cert)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code == 1

        captured = capsys.readouterr()
        assert (
            "math_interruptions" in captured.err or "math_interruptions" in captured.out
        )

    def test_verify_telemetry_paths_rejects_non_zero_math_interruptions(self, capsys):
        cert = build_cert("placeholder")
        cert["telemetry"]["math_interruptions"] = 2
        cert["telemetry"]["path_ranges"] = [{"start_bound": [], "end_bound": [10]}]

        with pytest.raises((SystemExit, AssertionError)):
            verify_telemetry_paths([cert])

    def test_native_validate_certificate_rejects_math_interruptions(self):
        import verification_lib

        cert = build_cert("placeholder")
        cert["telemetry"]["math_interruptions"] = 3
        pub_key = cert["public_key"]

        with pytest.raises(ValueError) as exc_info:
            verification_lib.validate_certificate(json.dumps(cert), pub_key)
        assert "math_interruptions" in str(exc_info.value)


class TestCandidateCertificateDiscovery:
    def test_discover_candidate_certificates_helper(self, tmp_path):
        from verify_cert import discover_candidate_certificates

        (tmp_path / "meta_certificate.json").write_text("{}")
        (tmp_path / "certificate_node1.json").write_text("{}")
        (tmp_path / "custom_cert.json").write_text("{}")
        (tmp_path / "proof_manifest.json").write_text("{}")
        (tmp_path / "unrelated.txt").write_text("hello")

        candidates = discover_candidate_certificates(str(tmp_path))
        assert candidates == [
            "certificate_node1.json",
            "custom_cert.json",
            "meta_certificate.json",
        ]
        assert "proof_manifest.json" not in candidates

    def test_cli_auto_discover_single_candidate(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        manifest = make_manifest()
        cert = build_cert("placeholder")

        bounds_content = b'{"dummy": "bounds"}'
        (tmp_path / "bounds_manifest.json").write_bytes(bounds_content)
        write_mock_manifest_files(str(tmp_path), manifest)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        cert["manifest_hash"] = manifest_hash

        trace_line = (
            json.dumps(
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "target_bound",
                    "event_kind": "prune",
                    "verification_status": "lean: UALBF.Engine.ruleA_safe",
                    "n_l": "100",
                    "s_l": "100",
                    "factors": [3],
                }
            )
            + "\n"
        )
        (tmp_path / "trace.jsonl").write_text(trace_line, encoding="utf-8")
        trace_hash = hashlib.sha256(trace_line.encode("utf-8")).hexdigest()
        cert["telemetry"]["trace_hash"] = trace_hash

        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": trace_hash,
            "factorization_depth": tel.get("factorization_depth", 0),
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex

        (tmp_path / "meta_certificate.json").write_text(json.dumps(cert))
        (tmp_path / "proof_manifest.json").write_text(manifest_content)

        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

        proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--allow-missing-sources",
                "--allow-logic-mismatch",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )

        assert (
            proc.returncode == 0
        ), f"Process failed with stderr:\n{proc.stderr}\nstdout:\n{proc.stdout}"
        assert (
            "Notice: Default certificate 'formal_certificate.json' not found."
            in proc.stdout
        )
        assert (
            "Auto-discovered candidate certificate: 'meta_certificate.json'"
            in proc.stdout
        )

    def test_cli_multiple_candidates_lists_and_shows_usage(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        (tmp_path / "cert1_cert.json").write_text("{}")
        (tmp_path / "cert2_cert.json").write_text("{}")

        proc = subprocess.run(
            [sys.executable, verify_cert_script],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )

        assert proc.returncode != 0
        assert (
            "ERROR: Default certificate 'formal_certificate.json' not found."
            in proc.stderr
        )
        assert (
            "Multiple candidate certificate files found in working directory:"
            in proc.stderr
        )
        assert "- cert1_cert.json" in proc.stderr
        assert "- cert2_cert.json" in proc.stderr
        assert "Usage: python3 verify_cert.py --cert <path_to_cert>" in proc.stderr

    def test_cli_zero_candidates_shows_diagnostic_and_help(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        proc = subprocess.run(
            [sys.executable, verify_cert_script],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )

        assert proc.returncode != 0
        assert (
            "ERROR: Default certificate 'formal_certificate.json' not found and no candidate certificate files exist"
            in proc.stderr
        )
        assert "Usage: python3 verify_cert.py --cert <path_to_cert>" in proc.stderr

    def test_cli_explicit_cert_bypasses_candidate_discovery(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        (tmp_path / "meta_certificate.json").write_text("{}")

        proc = subprocess.run(
            [sys.executable, verify_cert_script, "--cert", "custom_missing.json"],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )

        assert proc.returncode != 0
        assert "Auto-discovered candidate certificate" not in proc.stdout
        assert (
            "custom_missing.json" in proc.stdout or "custom_missing.json" in proc.stderr
        )


# ---------------------------------------------------------------------------
# Tests: Standalone Lean 4 proof-tree certificate verification
# ---------------------------------------------------------------------------


class TestProofTreeVerification:
    @staticmethod
    def _valid_small_tree():
        return {
            "bound": "8",
            "tree": {
                "node": "split_bipartition",
                "z_max": 2,
                "children": [
                    {
                        "z": 1,
                        "tree": {
                            "node": "leaf",
                            "reason": {"kind": "direct_check"},
                        },
                    }
                ],
            },
        }

    def test_valid_proof_tree_cli_passes(self, tmp_path):
        from verify_cert import find_lean_validator

        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        cert_file = tmp_path / "proof_tree_100.json"
        cert_file.write_text(json.dumps(self._valid_small_tree()), encoding="utf-8")

        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        proc = subprocess.run(
            [sys.executable, verify_cert_script, "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert (
            proc.returncode == 0
        ), f"Expected pass, got rc={proc.returncode}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        assert "no quasiperfect number exists for N" in proc.stdout

    @pytest.mark.parametrize(
        "name,payload,expected_fragment",
        [
            (
                "missing_child",
                {
                    "bound": "100",
                    "tree": {
                        "node": "split_bipartition",
                        "z_max": 10,
                        "children": [],
                    },
                },
                "missing required suffix child branch",
            ),
            (
                "altered_prime_witness",
                {
                    "bound": "100",
                    "tree": {
                        "node": "split_prime_power",
                        "p": 3,
                        "e": 1,
                        "not_div": {
                            "node": "leaf",
                            "reason": {"kind": "sieve_odd_square", "q": 9, "k": 1},
                        },
                        "exact": {"node": "leaf", "reason": {"kind": "rule_a"}},
                        "higher": {"node": "leaf", "reason": {"kind": "rule_a"}},
                    },
                },
                "splitPrimePower(p=3,e=1).not_div",
            ),
            (
                "cdg_forced_cascade",
                {
                    "bound": "100",
                    "tree": {
                        "node": "leaf",
                        "reason": {"kind": "cdg_forced_cascade"},
                    },
                },
                "cdg_forced_cascade",
            ),
            (
                "ruleB_pruning",
                {
                    "bound": "100",
                    "tree": {
                        "node": "leaf",
                        "reason": {"kind": "ruleB_pruning"},
                    },
                },
                "ruleB_pruning",
            ),
        ],
    )
    def test_tampered_or_unsound_proof_tree_rejected(
        self, tmp_path, name, payload, expected_fragment
    ):
        from verify_cert import find_lean_validator

        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        cert_file = tmp_path / f"bad_{name}.json"
        cert_file.write_text(json.dumps(payload), encoding="utf-8")

        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        proc = subprocess.run(
            [sys.executable, verify_cert_script, "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, f"Expected failure for {name}"
        combined = proc.stdout + proc.stderr
        assert (
            expected_fragment in combined
        ), f"Expected '{expected_fragment}' in:\n{combined}"


class TestStrictTraceAuditing:
    """Strict trace auditing, verification_status enforcement, and meta-cert trace checks."""

    @staticmethod
    def _write_trace(tmp_path, records, filename="trace.jsonl"):
        trace_path = os.path.join(tmp_path, filename)
        content = "".join(json.dumps(r) + "\n" for r in records)
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(content)
        digest = hashlib.sha256(content.encode("utf-8")).hexdigest()
        return trace_path, digest

    @pytest.mark.parametrize("bad_hash", ["", "   ", None])
    def test_empty_or_missing_trace_hash_rejected(self, tmp_path, bad_hash, capsys):
        trace_path, _ = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "target_bound",
                    "event_kind": "prune",
                    "verification_status": "lean: UALBF.Engine.ruleA_safe",
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                }
            ],
        )
        telemetry = {} if bad_hash is None else {"trace_hash": bad_hash}
        cert = {"telemetry": telemetry}

        with pytest.raises(SystemExit) as exc_info:
            verify_trace_file(cert, trace_path)
        assert exc_info.value.code == 1
        out = capsys.readouterr().out
        assert "telemetry.trace_hash is missing or empty" in out

    def test_trace_hash_mismatch_rejected(self, tmp_path, capsys):
        trace_path, _ = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "target_bound",
                    "event_kind": "prune",
                    "verification_status": "lean: UALBF.Engine.ruleA_safe",
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                }
            ],
        )
        cert = {"telemetry": {"trace_hash": "0" * 64}}

        with pytest.raises(SystemExit) as exc_info:
            verify_trace_file(cert, trace_path)
        assert exc_info.value.code == 1
        assert "Trace hash mismatch" in capsys.readouterr().out

    @pytest.mark.parametrize(
        "bad_status",
        [
            None,
            "",
            "proven",
            "lean:",
            "unproven: LLL lattice bound",
            "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (suffix bound assumed)",
            "partial: incomplete coverage",
        ],
    )
    def test_disallowed_verification_status_rejected_in_strict_mode(
        self, tmp_path, bad_status, capsys
    ):
        rec = {
            "work_unit_id": 0,
            "step_index": 0,
            "reason": "overflow_kill",
            "event_kind": "prune",
            "n_l": "9",
            "s_l": "13",
            "factors": [3],
        }
        if bad_status is not None:
            rec["verification_status"] = bad_status
        trace_path, digest = self._write_trace(tmp_path, [rec])
        cert = {"telemetry": {"trace_hash": digest}}

        with pytest.raises(SystemExit) as exc_info:
            verify_trace_file(cert, trace_path)
        assert exc_info.value.code == 1
        out = capsys.readouterr().out
        assert "ERROR:" in out

    def test_benign_diagnostic_events_allowed_but_spoofed_prune_rejected(
        self, tmp_path, capsys
    ):
        valid_records = [
            {
                "work_unit_id": 0,
                "step_index": 0,
                "reason": "overflow_kill",
                "event_kind": "prune",
                "verification_status": "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
                "n_l": "9",
                "s_l": "13",
                "factors": [3],
            },
            {
                "work_unit_id": 0,
                "step_index": 1,
                "reason": "euler_ceiling",
                "event_kind": "diagnostic",
                "verification_status": "diagnostic: Euler ceiling telemetry (non-pruning)",
                "n_l": "9",
                "s_l": "13",
                "factors": [3],
            },
            {
                "work_unit_id": 0,
                "step_index": 2,
                "reason": "raycast",
                "event_kind": "diagnostic",
                "verification_status": "diagnostic: handed off to ray casting (non-pruning)",
                "n_l": "9",
                "s_l": "13",
                "factors": [3],
            },
        ]
        trace_path, digest = self._write_trace(tmp_path, valid_records)
        verify_trace_file({"telemetry": {"trace_hash": digest}}, trace_path)
        out = capsys.readouterr().out
        assert "3 records, 2 diagnostic" in out

        # Spoofing event_kind="diagnostic" on a real prune reason must fail closed
        spoofed_path, spoofed_digest = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "overflow_kill",
                    "event_kind": "diagnostic",
                    "verification_status": "diagnostic: spoofed prune",
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                }
            ],
            filename="spoofed.jsonl",
        )
        with pytest.raises(SystemExit) as exc_info:
            verify_trace_file(
                {"telemetry": {"trace_hash": spoofed_digest}}, spoofed_path
            )
        assert exc_info.value.code == 1

    def test_allow_conditional_traces_opt_in_warns_and_still_rejects_unproven(
        self, tmp_path, capsys
    ):
        cond_path, cond_digest = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "dynamic_starvation",
                    "event_kind": "prune",
                    "verification_status": "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)",
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                }
            ],
            filename="cond.jsonl",
        )
        verify_trace_file(
            {"telemetry": {"trace_hash": cond_digest}},
            cond_path,
            allow_conditional_traces=True,
        )
        out = capsys.readouterr().out
        assert "WARNING: Trace contains 1 conditional prune record(s)!" in out
        assert "NOT an unconditional formal exhaustion proof" in out

        unproven_path, unproven_digest = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "lattice_lll",
                    "event_kind": "prune",
                    "verification_status": "unproven: LLL lattice bound",
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                }
            ],
            filename="unproven.jsonl",
        )
        with pytest.raises(SystemExit) as exc_info:
            verify_trace_file(
                {"telemetry": {"trace_hash": unproven_digest}},
                unproven_path,
                allow_conditional_traces=True,
            )
        assert exc_info.value.code == 1

    def test_cli_missing_trace_file_exits_1(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        manifest = make_manifest()
        cert = build_cert("placeholder")
        bounds_content = b'{"dummy": "bounds"}'
        (tmp_path / "bounds_manifest.json").write_bytes(bounds_content)
        write_mock_manifest_files(str(tmp_path), manifest)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        cert["manifest_hash"] = manifest_hash
        cert["telemetry"]["trace_hash"] = "a" * 64

        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": tel["trace_hash"],
            "factorization_depth": tel.get("factorization_depth", 0),
            "path_ranges": tel["path_ranges"],
        }
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex

        (tmp_path / "formal_certificate.json").write_text(json.dumps(cert))
        (tmp_path / "proof_manifest.json").write_text(manifest_content)

        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--allow-missing-sources",
                "--allow-logic-mismatch",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert proc.returncode == 1
        assert "ERROR: Trace file 'trace.jsonl' not found." in proc.stdout

    def test_meta_certificate_cli_rejects_empty_leaf_trace_hash_and_missing_trace(
        self, tmp_path
    ):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        manifest = make_manifest()
        bounds_content = b'{"dummy": "bounds"}'
        (tmp_path / "bounds_manifest.json").write_bytes(bounds_content)
        write_mock_manifest_files(str(tmp_path), manifest)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        (tmp_path / "proof_manifest.json").write_text(manifest_content)

        seed = bytes([0x42] * 32)
        private_key = Ed25519PrivateKey.from_private_bytes(seed)
        pub_hex = (
            private_key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        )

        def make_leaf(t_min, t_max, path_ranges, trace_hash):
            leaf = build_cert(
                manifest["bounds_manifest_hash"],
                target_min_log10=t_min,
                target_max_log10=t_max,
                path_ranges=path_ranges,
            )
            leaf["manifest_hash"] = manifest_hash
            leaf["telemetry"]["trace_hash"] = trace_hash
            tel = leaf["telemetry"]
            map_obj = {
                "manifest_hash": manifest_hash,
                "verified_logic_hash": leaf["verified_logic_hash"],
                "total_branches_searched": tel["total_branches_searched"],
                "target_min_log10": tel["target_min_log10"],
                "target_max_log10": tel["target_max_log10"],
                "trace_hash": trace_hash,
                "factorization_depth": tel.get("factorization_depth", 0),
                "path_ranges": tel["path_ranges"],
            }
            payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
            leaf["signature"] = private_key.sign(payload.encode("utf-8")).hex()
            leaf["public_key"] = pub_hex
            return leaf

        # Case 1: leaf with empty trace_hash must fail
        leaf_empty = make_leaf(35, 37, [{"start_bound": [], "end_bound": []}], "")
        meta_empty = {
            "meta_manifest_hash": manifest_hash,
            "aggregated_signatures": [leaf_empty["signature"]],
            "telemetry": leaf_empty["telemetry"],
            "total_nodes": 1,
            "node_certificates": [leaf_empty],
            "is_conditional": False,
            "conjecture": None,
            "compositeness_witnesses": None,
        }
        meta_empty_path = tmp_path / "meta_empty.json"
        meta_empty_path.write_text(json.dumps(meta_empty))

        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        proc_empty = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                str(meta_empty_path),
                "--manifest",
                str(tmp_path / "proof_manifest.json"),
                "--allow-logic-mismatch",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert proc_empty.returncode == 1
        assert "telemetry.trace_hash is missing or empty" in proc_empty.stdout

        # Case 2: leaf with valid trace_hash but missing trace file must fail
        trace_path, digest = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "overflow_kill",
                    "event_kind": "prune",
                    "verification_status": "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                }
            ],
            filename="leaf_trace.jsonl",
        )
        leaf_valid = make_leaf(35, 37, [{"start_bound": [], "end_bound": []}], digest)
        meta_valid = {
            "meta_manifest_hash": manifest_hash,
            "aggregated_signatures": [leaf_valid["signature"]],
            "telemetry": leaf_valid["telemetry"],
            "total_nodes": 1,
            "node_certificates": [leaf_valid],
            "is_conditional": False,
            "conjecture": None,
            "compositeness_witnesses": None,
        }
        meta_valid_path = tmp_path / "meta_valid.json"
        meta_valid_path.write_text(json.dumps(meta_valid))

        proc_missing_trace = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                str(meta_valid_path),
                "--manifest",
                str(tmp_path / "proof_manifest.json"),
                "--trace",
                str(tmp_path / "does_not_exist.jsonl"),
                "--allow-logic-mismatch",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert proc_missing_trace.returncode == 1
        assert "not found" in proc_missing_trace.stdout

        # Case 3: matching trace file + pinned persistent public key passes
        proc_ok = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                str(meta_valid_path),
                "--manifest",
                str(tmp_path / "proof_manifest.json"),
                "--trace",
                trace_path,
                "--allow-logic-mismatch",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert (
            proc_ok.returncode == 0
        ), f"stdout:\n{proc_ok.stdout}\nstderr:\n{proc_ok.stderr}"
        assert "meta-certificate leaf trace digest(s) verified." in proc_ok.stdout


class TestCompleteIntervalBipartitionGating:
    """Tests that verify_cert.py accepts complete dynamic runs and rejects incomplete runs."""

    def test_complete_dynamic_interval_run_passes(self, capsys):
        """A run with sieve_limit=0, max_exponent=0, math_interruptions=0, bounds_exceeded=False passes."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"].update(
            {
                "sieve_limit": 0,
                "max_exponent": 0,
                "math_interruptions": 0,
                "bounds_exceeded": False,
            }
        )
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]
        try:
            verified = verify_certificate(cert_path, manifest_path)
            assert verified["telemetry"]["math_interruptions"] == 0
            assert verified["telemetry"]["bounds_exceeded"] is False
            captured = capsys.readouterr()
            assert "Complete interval bipartition search" in captured.out
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)

    def test_bounds_exceeded_true_is_rejected(self, capsys):
        """A certificate with bounds_exceeded=True must be rejected by verify_certificate."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"].update(
            {
                "sieve_limit": 0,
                "max_exponent": 0,
                "math_interruptions": 0,
                "bounds_exceeded": True,
            }
        )
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]
        try:
            with pytest.raises(SystemExit) as exc_info:
                verify_certificate(cert_path, manifest_path)
            assert exc_info.value.code == 1
            captured = capsys.readouterr()
            assert (
                "bounds_exceeded" in captured.out or "bounds_exceeded" in captured.err
            )
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)

    def test_nonzero_math_interruptions_is_rejected(self, capsys):
        """A certificate with math_interruptions > 0 must be rejected by verify_certificate."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"].update(
            {
                "sieve_limit": 0,
                "max_exponent": 0,
                "math_interruptions": 1,
                "bounds_exceeded": False,
            }
        )
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]
        try:
            with pytest.raises(SystemExit) as exc_info:
                verify_certificate(cert_path, manifest_path)
            assert exc_info.value.code == 1
            captured = capsys.readouterr()
            assert (
                "math_interruptions" in captured.out
                or "math_interruptions" in captured.err
                or "interruption" in captured.out.lower()
            )
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)


class TestVerifyCertJsonMode:
    """Tests for verify_cert.py --json mode, clean stdout separation, and typed exit codes."""

    def _prepare_signed_fixture(self, tmp_path):
        trace_line = (
            json.dumps(
                {
                    "partition": "divisible_by_3",
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "ruleA_pruning",
                    "verification_status": "lean:UALBF.Pure.Arithmetic.foo",
                }
            )
            + "\n"
        )
        trace_path = tmp_path / "trace.jsonl"
        trace_path.write_text(trace_line, encoding="utf-8")
        canonical_trace = canonicalize_trace(str(trace_path))
        trace_hash = hashlib.sha256(canonical_trace.encode("utf-8")).hexdigest()

        manifest = make_manifest()
        cert = build_cert("placeholder", target_min_log10=35, target_max_log10=45)
        cert["telemetry"]["trace_hash"] = trace_hash
        cert_path, manifest_path = write_files(manifest, cert)

        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]
        return cert_path, manifest_path, str(trace_path), env

    def test_json_mode_success_emits_single_json_envelope(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        cert_path, manifest_path, trace_path, env = self._prepare_signed_fixture(
            tmp_path
        )

        proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                str(cert_path),
                "--manifest",
                str(manifest_path),
                "--trace",
                str(trace_path),
                "--allow-logic-mismatch",
                "--json",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert proc.returncode == 0, f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        payload = json.loads(proc.stdout)
        assert payload["status"] == "ok"
        assert payload["tool"] == "verify_cert"
        assert payload["mode"] == "single_certificate"
        assert payload["exit_code"] == 0
        assert isinstance(payload["summary"], dict)
        assert payload["summary"]["target_min_log10"] == 35
        assert payload["summary"]["target_max_log10"] == 45
        assert all(not d.lower().startswith("error:") for d in payload["diagnostics"])

    def test_json_mode_trace_missing_exits_1(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        cert_path, manifest_path, _, env = self._prepare_signed_fixture(tmp_path)

        proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                str(cert_path),
                "--manifest",
                str(manifest_path),
                "--trace",
                str(tmp_path / "missing_trace.jsonl"),
                "--allow-logic-mismatch",
                "--json",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert proc.returncode == 1
        payload = json.loads(proc.stdout)
        assert payload["status"] == "error"
        assert payload["tool"] == "verify_cert"
        assert payload["mode"] == "single_certificate"
        assert payload["exit_code"] == 1
        assert any("Trace file" in d for d in payload["diagnostics"])

    def test_json_mode_manifest_mismatch_exits_3(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        cert_path, manifest_path, trace_path, env = self._prepare_signed_fixture(
            tmp_path
        )
        # Tamper bounds_manifest.json to trigger bounds manifest hash mismatch
        bounds_file = os.path.join(
            os.path.dirname(manifest_path), "bounds_manifest.json"
        )
        with open(bounds_file, "wb") as bf:
            bf.write(b'{"tampered": true}')

        proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                str(cert_path),
                "--manifest",
                str(manifest_path),
                "--trace",
                str(trace_path),
                "--allow-logic-mismatch",
                "--json",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert proc.returncode == 3
        payload = json.loads(proc.stdout)
        assert payload["status"] == "error"
        assert payload["tool"] == "verify_cert"
        assert payload["exit_code"] == 3
        assert any("Bounds manifest hash mismatch" in d for d in payload["diagnostics"])

    def test_json_mode_config_error_exits_2(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        empty_dir = tmp_path / "empty_certs"
        empty_dir.mkdir()

        proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                str(empty_dir),
                "--json",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 2
        payload = json.loads(proc.stdout)
        assert payload["status"] == "error"
        assert payload["tool"] == "verify_cert"
        assert payload["exit_code"] == 2
        assert any(
            "No .json certificate files found" in d for d in payload["diagnostics"]
        )


class TestSinglePassTraceAndManifestReuse:
    """Regression tests for single-pass trace canonicalization and manifest reuse."""

    @staticmethod
    def _make_valid_trace_lines(count: int, theorem: str = "UALBF.Pure.Sample.thm"):
        lines = []
        for i in range(count):
            rec = {
                "partition": "divisible_by_3" if i % 2 == 0 else "coprime_to_3",
                "work_unit_id": count - i,
                "step_index": i,
                "reason": "touchard",
                "event_kind": "prune",
                "verification_status": f"lean: {theorem}",
                "n_l": str(i + 1),
                "s_l": str(2 * i + 1),
                "factors": [3, 5],
            }
            lines.append(json.dumps(rec))
        return lines

    def test_single_trace_reads_and_parses_once_per_line(self, tmp_path):
        trace_path = str(tmp_path / "single.jsonl")
        raw_lines = self._make_valid_trace_lines(5)
        # Include blank lines to ensure they are skipped without extra parses
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write("\n" + "\n\n".join(raw_lines) + "\n")

        canonical = verify_cert.canonicalize_trace(trace_path)
        expected_hash = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
        cert = {"telemetry": {"trace_hash": expected_hash}}

        counts = {"trace_reads": 0, "loads_calls": 0}
        orig_open = builtins.open
        orig_loads = cert_util.BoundedJSONLoader.loads

        def counting_open(file, *args, **kwargs):
            p = os.fspath(file) if isinstance(file, (str, bytes, os.PathLike)) else ""
            if isinstance(p, bytes):
                p = p.decode("utf-8", errors="replace")
            if os.path.abspath(p) == os.path.abspath(trace_path):
                counts["trace_reads"] += 1
            return orig_open(file, *args, **kwargs)

        def counting_loads(self, s, **kwargs):
            counts["loads_calls"] += 1
            return orig_loads(self, s, **kwargs)

        with (
            mock.patch.object(builtins, "open", side_effect=counting_open),
            mock.patch.object(
                cert_util.BoundedJSONLoader,
                "loads",
                autospec=True,
                side_effect=counting_loads,
            ),
        ):
            verify_cert.verify_trace_file(cert, trace_path)

        assert counts["trace_reads"] == 1
        assert counts["loads_calls"] == len(raw_lines)

    def test_meta_certificate_traces_read_and_parse_once_and_discard_unmatched(
        self, tmp_path
    ):
        trace_dir = tmp_path / "traces"
        trace_dir.mkdir()

        leaf_specs = [
            ("leaf0.jsonl", 4),
            ("leaf1.jsonl", 3),
        ]
        leaf_certs = []
        expected_loads = 0
        expected_files = []

        for fname, n_lines in leaf_specs:
            p = str(trace_dir / fname)
            lines = self._make_valid_trace_lines(n_lines)
            with open(p, "w", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")
            digest = hashlib.sha256(
                verify_cert.canonicalize_trace(p).encode("utf-8")
            ).hexdigest()
            leaf_certs.append({"telemetry": {"trace_hash": digest}})
            expected_loads += n_lines
            expected_files.append(os.path.abspath(p))

        # Add a duplicate leaf referencing leaf0's digest to ensure reuse without re-read
        leaf_certs.append(
            {"telemetry": {"trace_hash": leaf_certs[0]["telemetry"]["trace_hash"]}}
        )

        # Add an unmatched candidate trace in the same directory
        unmatched_path = str(trace_dir / "unmatched.jsonl")
        unmatched_lines = self._make_valid_trace_lines(2)
        with open(unmatched_path, "w", encoding="utf-8") as f:
            f.write("\n".join(unmatched_lines) + "\n")
        expected_loads += len(unmatched_lines)
        expected_files.append(os.path.abspath(unmatched_path))

        file_reads = {p: 0 for p in expected_files}
        loads_calls = 0
        orig_open = builtins.open
        orig_loads = cert_util.BoundedJSONLoader.loads

        def counting_open(file, *args, **kwargs):
            p = os.fspath(file) if isinstance(file, (str, bytes, os.PathLike)) else ""
            if isinstance(p, bytes):
                p = p.decode("utf-8", errors="replace")
            abs_p = os.path.abspath(p)
            if abs_p in file_reads:
                file_reads[abs_p] += 1
            return orig_open(file, *args, **kwargs)

        def counting_loads(self, s, **kwargs):
            nonlocal loads_calls
            loads_calls += 1
            return orig_loads(self, s, **kwargs)

        with (
            mock.patch.object(builtins, "open", side_effect=counting_open),
            mock.patch.object(
                cert_util.BoundedJSONLoader,
                "loads",
                autospec=True,
                side_effect=counting_loads,
            ),
        ):
            verify_cert.verify_meta_certificate_traces(leaf_certs, [str(trace_dir)])

        for path, read_count in file_reads.items():
            assert read_count == 1, f"Expected 1 read for {path}, got {read_count}"
        assert loads_calls == expected_loads

    def test_single_cert_cli_reads_manifest_and_trace_once(self, tmp_path, monkeypatch):
        theorem_name = "UALBF.Pure.Sample.sample_thm"
        lean_dir = tmp_path / "lean4-proofs" / "UALBF" / "Pure"
        lean_dir.mkdir(parents=True)
        lean_file = lean_dir / "Sample.lean"
        lean_content = b"theorem sample_thm : True := trivial\n"
        lean_file.write_bytes(lean_content)
        lean_hash = hashlib.sha256(lean_content).hexdigest()

        bounds_path = tmp_path / "bounds_manifest.json"
        bounds_bytes = b'{"dummy": "bounds"}\n'
        bounds_path.write_bytes(bounds_bytes)
        bounds_hash = hashlib.sha256(bounds_bytes).hexdigest()

        manifest = {
            "status": "verified",
            "bounds_manifest_hash": bounds_hash,
            "proof_files": [{"file": "UALBF/Pure/Sample.lean", "checksum": lean_hash}],
            "theorems": [
                {
                    "name": theorem_name,
                    "file": "UALBF/Pure/Sample.lean",
                    "status": "proven",
                    "checksum": lean_hash,
                }
            ],
        }
        manifest_path = tmp_path / "proof_manifest.json"
        manifest_bytes = json.dumps(manifest).encode("utf-8")
        manifest_path.write_bytes(manifest_bytes)
        manifest_hash = hashlib.sha256(manifest_bytes).hexdigest()

        trace_path = tmp_path / "trace.jsonl"
        trace_lines = self._make_valid_trace_lines(4, theorem=theorem_name)
        trace_path.write_text("\n".join(trace_lines) + "\n", encoding="utf-8")
        trace_hash = hashlib.sha256(
            verify_cert.canonicalize_trace(str(trace_path)).encode("utf-8")
        ).hexdigest()

        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        logic_hash = "0" * 64
        tel = {
            "target_min_log10": 35,
            "target_max_log10": 36,
            "sieve_limit": 250000,
            "max_exponent": 4,
            "prefix_stop": 100000000000,
            "total_branches_searched": 100,
            "abundance_pruned": 10,
            "search_space_density": 0.0042,
            "phase2_execution_time_ms": 100,
            "total_execution_time_ms": 120,
            "raycast_pruned": 5,
            "math_interruptions": 0,
            "trace_hash": trace_hash,
            "path_ranges": [{"start_bound": [], "end_bound": []}],
        }
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": logic_hash,
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel["target_min_log10"],
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": trace_hash,
            "factorization_depth": 0,
            "math_interruptions": 0,
            "path_ranges": tel["path_ranges"],
        }
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        cert = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": logic_hash,
            "public_key": pub_hex,
            "signature": priv.sign(payload.encode("utf-8")).hex(),
            "engine_version": "1.0.0",
            "commit_hash": "0" * 40,
            "telemetry": tel,
        }
        cert_path = tmp_path / "formal_certificate.json"
        cert_path.write_text(json.dumps(cert), encoding="utf-8")

        monkeypatch.setenv("UALBF_TRUSTED_PUBLIC_KEY", pub_hex)
        monkeypatch.chdir(tmp_path)

        counts = {"manifest_reads": 0, "trace_reads": 0, "trace_loads": 0}
        orig_open = builtins.open
        orig_loads = cert_util.BoundedJSONLoader.loads

        def counting_open(file, *args, **kwargs):
            p = os.fspath(file) if isinstance(file, (str, bytes, os.PathLike)) else ""
            if isinstance(p, bytes):
                p = p.decode("utf-8", errors="replace")
            abs_p = os.path.abspath(p)
            if abs_p == os.path.abspath(str(manifest_path)):
                counts["manifest_reads"] += 1
            elif abs_p == os.path.abspath(str(trace_path)):
                counts["trace_reads"] += 1
            return orig_open(file, *args, **kwargs)

        def counting_loads(self, s, **kwargs):
            res = orig_loads(self, s, **kwargs)
            if isinstance(res, dict) and res.get("reason") == "touchard":
                counts["trace_loads"] += 1
            return res

        argv = [
            "verify_cert.py",
            "--cert",
            str(cert_path),
            "--manifest",
            str(manifest_path),
            "--trace",
            str(trace_path),
            "--allow-logic-mismatch",
        ]
        with (
            mock.patch.object(sys, "argv", argv),
            mock.patch.object(builtins, "open", side_effect=counting_open),
            mock.patch.object(
                cert_util.BoundedJSONLoader,
                "loads",
                autospec=True,
                side_effect=counting_loads,
            ),
        ):
            verify_cert.main()

        assert counts["manifest_reads"] == 1
        assert counts["trace_reads"] == 1
        assert counts["trace_loads"] == len(trace_lines)

    def test_malformed_json_reports_hash_mismatch_first_and_parse_error_on_match(
        self, tmp_path, capsys
    ):
        trace_path = str(tmp_path / "malformed.jsonl")
        valid_line = self._make_valid_trace_lines(1)[0]
        bad_line = "{not valid json"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(bad_line + "\n" + valid_line + "\n")

        canonical = verify_cert.canonicalize_trace(trace_path)
        assert canonical == valid_line + "\n" + bad_line + "\n"
        good_hash = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

        # Hash mismatch must be reported before parse error
        with pytest.raises(SystemExit) as exc_mismatch:
            verify_cert.verify_trace_file(
                {"telemetry": {"trace_hash": "0" * 64}}, trace_path
            )
        assert exc_mismatch.value.code == 1
        assert "ERROR: Trace hash mismatch!" in capsys.readouterr().out

        # Matching hash must raise the deferred parse error
        with pytest.raises(SystemExit) as exc_parse:
            verify_cert.verify_trace_file(
                {"telemetry": {"trace_hash": good_hash}}, trace_path
            )
        assert exc_parse.value.code == 1
        assert "ERROR: Trace format invalid:" in capsys.readouterr().out

    def test_non_dict_json_sorts_last_and_reports_expected_json_object(
        self, tmp_path, capsys
    ):
        trace_path = str(tmp_path / "non_dict.jsonl")
        valid_line = self._make_valid_trace_lines(1)[0]
        non_dict_line = "[1, 2, 3]"
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(non_dict_line + "\n" + valid_line + "\n")

        canonical = verify_cert.canonicalize_trace(trace_path)
        assert canonical == valid_line + "\n" + non_dict_line + "\n"
        good_hash = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

        with pytest.raises(SystemExit) as exc_info:
            verify_cert.verify_trace_file(
                {"telemetry": {"trace_hash": good_hash}}, trace_path
            )
        assert exc_info.value.code == 1
        assert (
            f"ERROR: Invalid trace record (expected JSON object): {non_dict_line}"
            in capsys.readouterr().out
        )

    def test_depth_overflow_line_deferred_until_after_digest_check(
        self, tmp_path, capsys
    ):
        trace_path = str(tmp_path / "deep.jsonl")
        deep_line = '{"a":' * 15 + "1" + "}" * 15
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(deep_line + "\n")

        canonical = verify_cert.canonicalize_trace(trace_path)
        good_hash = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

        with pytest.raises(SystemExit) as exc_info:
            verify_cert.verify_trace_file(
                {"telemetry": {"trace_hash": good_hash}}, trace_path
            )
        assert exc_info.value.code == 1
        out = capsys.readouterr().out
        assert "ERROR: Trace format invalid:" in out
        assert "depth" in out.lower()

    def test_unproven_theorem_rejected_with_manifest_ctx_without_disk_read(
        self, tmp_path, capsys
    ):
        trace_path = str(tmp_path / "unproven.jsonl")
        line = self._make_valid_trace_lines(1, theorem="UALBF.Pure.Unproven.thm")[0]
        with open(trace_path, "w", encoding="utf-8") as f:
            f.write(line + "\n")
        good_hash = hashlib.sha256(
            verify_cert.canonicalize_trace(trace_path).encode("utf-8")
        ).hexdigest()

        manifest_ctx = cert_util.VerifiedManifestContext(
            manifest_path="/virtual/proof_manifest.json",
            manifest_hash="a" * 64,
            manifest={
                "theorems": [
                    {"name": "UALBF.Pure.Other.proven_thm", "status": "proven"}
                ]
            },
            bounds_manifest_hash="b" * 64,
        )

        with pytest.raises(SystemExit) as exc_info:
            verify_cert.verify_trace_file(
                {"telemetry": {"trace_hash": good_hash}},
                trace_path,
                manifest_ctx=manifest_ctx,
            )
        assert exc_info.value.code == 1
        out = capsys.readouterr().out
        assert "not a proven theorem in manifest '/virtual/proof_manifest.json'" in out
