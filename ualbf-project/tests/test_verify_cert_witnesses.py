"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib
import json
import os
import subprocess  # noqa: F401
import sys  # noqa: F401
import tempfile  # noqa: F401
from unittest import mock

import pytest

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # noqa: F401
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # noqa: F401
    Encoding,
    PublicFormat,
)
from verify_cert_helpers import (  # noqa: F401
    _CURRENT_EXPECTED_LOGIC_HASH,
    build_cert,
    make_manifest,
    mock_hash_tcb,
    sign_payload,
    write_files,
    write_mock_manifest_files,
)

import cert_util  # noqa: F401
from cert_util import (  # noqa: F401
    CertificateValidationError,
    load_and_validate_cert,
)
from verify_cert import (  # noqa: F401
    check_continuity,
    verify_telemetry_paths,
    verify_trace_file,
)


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
    with open(bounds_path, "wb") as bf:
        bf.write(bounds_content)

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
        if "math_interruptions" in tel:
            map_obj["math_interruptions"] = tel["math_interruptions"]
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

    # Case 4: Candidate >= 2^64 is rejected when Lean 4 validator is unavailable
    out_of_bounds_witnesses = [
        {"candidate": 18446744073709551616, "witness_type": "divisor", "witness": 2}
    ]
    cert_oob = build_signed_cert_with_comp_witnesses(out_of_bounds_witnesses)
    cert_oob_path = os.path.join(str(tmp_path), "cert_oob.json")
    with open(cert_oob_path, "w") as f:
        json.dump(cert_oob, f)

    with (
        mock.patch(
            "verifier_lib.witnesses._run_lean_witness_validator", return_value=False
        ),
        pytest.raises(SystemExit) as excinfo,
    ):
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


def test_reject_legacy_gpu_witnesses_fail_closed(tmp_path, capsys):
    """
    Validates fail-closed behavior for legacy or crafted 'gpu_witnesses' payloads:
    1. A certificate omitting 'gpu_witnesses' passes offline verification.
    2. A certificate with 'gpu_witnesses': null passes offline verification.
    3. A certificate with any non-null 'gpu_witnesses' value (including [] or a
       non-empty list) fails closed with exit status 1 and a clear error message.
    """
    import hashlib
    import json
    import os

    import pytest

    from verify_cert import verify_certificate

    bounds_manifest = {
        "search_bounds": {"target_min_log10": {"value": 37, "is_axiomatic": False}},
        "lattice_precision_tolerance": 1e-9,
    }
    bounds_content = json.dumps(bounds_manifest).encode("utf-8")
    bounds_hash = hashlib.sha256(bounds_content).hexdigest()
    bounds_path = os.path.join(str(tmp_path), "bounds_manifest.json")
    with open(bounds_path, "wb") as bf:
        bf.write(bounds_content)

    manifest = make_manifest()
    manifest["bounds_manifest_hash"] = bounds_hash
    manifest_content = json.dumps(manifest)
    manifest_path = os.path.join(str(tmp_path), "proof_manifest.json")
    with open(manifest_path, "w") as f:
        f.write(manifest_content)

    def build_signed_cert(include_gpu_witnesses=False, gpu_witnesses_value=None):
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        cert = build_cert(manifest_hash)
        cert["manifest_hash"] = manifest_hash
        if include_gpu_witnesses:
            cert["gpu_witnesses"] = gpu_witnesses_value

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
        if "math_interruptions" in tel:
            map_obj["math_interruptions"] = tel["math_interruptions"]
        if "bounds_exceeded" in tel:
            map_obj["bounds_exceeded"] = tel["bounds_exceeded"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        return cert

    os.environ["UALBF_PROOF_MANIFEST"] = manifest_path

    # Case 1: Omitting gpu_witnesses passes
    cert_omitted = build_signed_cert(include_gpu_witnesses=False)
    cert_omitted_path = os.path.join(str(tmp_path), "cert_no_gpu.json")
    with open(cert_omitted_path, "w") as f:
        json.dump(cert_omitted, f)
    verify_certificate(cert_omitted_path, manifest_path)

    # Case 2: Explicit null gpu_witnesses passes
    cert_null = build_signed_cert(include_gpu_witnesses=True, gpu_witnesses_value=None)
    cert_null_path = os.path.join(str(tmp_path), "cert_null_gpu.json")
    with open(cert_null_path, "w") as f:
        json.dump(cert_null, f)
    verify_certificate(cert_null_path, manifest_path)

    # Case 3: Non-null empty list gpu_witnesses fails closed with status 1
    cert_empty_list = build_signed_cert(
        include_gpu_witnesses=True, gpu_witnesses_value=[]
    )
    cert_empty_list_path = os.path.join(str(tmp_path), "cert_empty_gpu.json")
    with open(cert_empty_list_path, "w") as f:
        json.dump(cert_empty_list, f)
    capsys.readouterr()
    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_empty_list_path, manifest_path)
    assert excinfo.value.code == 1
    assert "gpu_witnesses" in capsys.readouterr().err

    # Case 4: Legacy non-empty gpu_witnesses payload fails closed with status 1
    cert_legacy = build_signed_cert(
        include_gpu_witnesses=True,
        gpu_witnesses_value=[{"p": 3, "two_e": 2, "residues": [1, 3, 6, 2]}],
    )
    cert_legacy_path = os.path.join(str(tmp_path), "cert_legacy_gpu.json")
    with open(cert_legacy_path, "w") as f:
        json.dump(cert_legacy, f)
    capsys.readouterr()
    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_legacy_path, manifest_path)
    assert excinfo.value.code == 1
    assert "gpu_witnesses" in capsys.readouterr().err
