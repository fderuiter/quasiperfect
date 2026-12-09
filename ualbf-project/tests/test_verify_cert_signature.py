"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib  # noqa: F401
import json  # noqa: F401
import os  # noqa: F401
import subprocess  # noqa: F401
import sys  # noqa: F401
import tempfile  # noqa: F401
from unittest import mock  # noqa: F401

import pytest

pytest.importorskip("cryptography")

import cert_util  # noqa: E402, F401
from cert_util import (  # noqa: E402, F401
    CertificateValidationError,
    load_and_validate_cert,
)
from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # noqa: E402, F401
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # noqa: E402, F401
    Encoding,
    PublicFormat,
)
from verify_cert import (  # noqa: E402, F401
    check_continuity,
    verify_certificate,
    verify_telemetry_paths,
    verify_trace_file,
)
from verify_cert_helpers import (  # noqa: E402, F401
    _CURRENT_EXPECTED_LOGIC_HASH,
    build_cert,
    make_manifest,
    mock_hash_tcb,
    sign_payload,
    write_files,
    write_mock_manifest_files,
)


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
                "sieve_limit": 0,
                "max_exponent": 0,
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
        if "math_interruptions" in tel:
            map_obj["math_interruptions"] = tel["math_interruptions"]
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
        if "math_interruptions" in tel:
            map_obj["math_interruptions"] = tel["math_interruptions"]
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
