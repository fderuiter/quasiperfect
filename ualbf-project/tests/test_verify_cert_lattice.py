"""Post-execution Schmidt-bound lattice certification tests split from test_verify_cert.py."""

import hashlib
import json
import os

import pytest

pytest.importorskip("cryptography")

from verify_cert_helpers import (  # noqa: F401
    build_cert,
    make_manifest,
    mock_hash_tcb,
    sign_payload,
)

from verify_cert import verify_certificate


def _setup_lattice_fixture(tmp_path):
    """Create bounds_manifest.json, proof_manifest.json, and a cert builder."""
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

    os.environ["UALBF_PROOF_MANIFEST"] = manifest_path

    def build_signed_cert_with_witnesses(witnesses, filename):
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
        if "math_interruptions" in tel:
            map_obj["math_interruptions"] = tel["math_interruptions"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
        cert_path = os.path.join(str(tmp_path), filename)
        with open(cert_path, "w") as f:
            json.dump(cert, f)
        return cert_path

    return manifest_path, build_signed_cert_with_witnesses


def test_post_execution_schmidt_bound_valid_witness(tmp_path):
    """Valid LLL-reduced lattice witness satisfying Schmidt bound passes."""
    manifest_path, write_cert = _setup_lattice_fixture(tmp_path)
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
    cert_path = write_cert(valid_witnesses, "cert_valid.json")
    verify_certificate(cert_path, manifest_path)


def test_post_execution_schmidt_bound_rejects_non_unimodular_and_invalid_bounds(
    tmp_path,
):
    """Reject non-unimodular U, invalid Schmidt bound, and out-of-bounds epsilon."""
    manifest_path, write_cert = _setup_lattice_fixture(tmp_path)

    # Non-unimodular transformation matrix (det = 2)
    non_unimodular_witnesses = [
        {
            "dimension": 3,
            "w": ["100", "200"],
            "t": "50",
            "transformation_matrix": [
                ["2", "0", "0"],
                ["0", "1", "0"],
                ["0", "0", "1"],
            ],
            "epsilon": 1e-15,
            "target_log": 0.1,
        }
    ]
    cert_uni = write_cert(non_unimodular_witnesses, "cert_invalid_uni.json")
    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_uni, manifest_path)
    assert excinfo.value.code == 1

    # Invalid Schmidt bound (diff = -1.75 <= 0)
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
    cert_bound = write_cert(invalid_bound_witnesses, "cert_invalid_bound.json")
    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_bound, manifest_path)
    assert excinfo.value.code == 1

    # Out-of-bounds epsilon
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
            "epsilon": 0.5,
            "target_log": 0.1,
        }
    ]
    cert_eps = write_cert(out_of_bounds_epsilon_witnesses, "cert_invalid_eps.json")
    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_eps, manifest_path)
    assert excinfo.value.code == 1


def test_post_execution_schmidt_bound_rejects_borderline_and_non_lll(tmp_path):
    """Reject borderline exact-rational Schmidt bound, non-size-reduced, and Lovasz violations."""
    manifest_path, write_cert = _setup_lattice_fixture(tmp_path)

    # Borderline Schmidt bound strictly below exact radius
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
    cert_borderline = write_cert(borderline_witnesses, "cert_borderline.json")
    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_borderline, manifest_path)
    assert excinfo.value.code == 1

    # Basis not size-reduced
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
    cert_non_sizered = write_cert(non_sizered_witnesses, "cert_non_sizered.json")
    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_non_sizered, manifest_path)
    assert excinfo.value.code == 1

    # Basis size-reduced but violates Lovasz condition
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
    cert_non_lovasz = write_cert(non_lovasz_witnesses, "cert_non_lovasz.json")
    with pytest.raises(SystemExit) as excinfo:
        verify_certificate(cert_non_lovasz, manifest_path)
    assert excinfo.value.code == 1
