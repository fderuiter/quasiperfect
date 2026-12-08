"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib  # noqa: F401
import json  # noqa: F401
import os  # noqa: F401
import subprocess  # noqa: F401
import sys  # noqa: F401
import tempfile  # noqa: F401
from unittest import mock  # noqa: F401
import pytest  # type: ignore

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # type: ignore  # noqa: E402, F401
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # type: ignore  # noqa: E402, F401
    Encoding,
    PublicFormat,
)

import cert_util  # noqa: E402, F401
from cert_util import (  # noqa: E402, F401
    CertificateValidationError,
    load_and_validate_cert,
)
from verify_cert import (  # noqa: E402, F401
    check_continuity,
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
