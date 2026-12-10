"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib
import json
import os
import subprocess  # noqa: F401
import sys  # noqa: F401
import tempfile  # noqa: F401
from unittest import mock  # noqa: F401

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

import cert_util
from cert_util import (  # noqa: F401
    CertificateValidationError,
    load_and_validate_cert,
)
from verify_cert import (  # noqa: F401
    check_continuity,
    verify_certificate,
    verify_telemetry_paths,
    verify_trace_file,
)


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

    def test_path_ranges_gap_fails_and_writes_recovery(self, tmp_path):
        """If there is a gap in path ranges, verification fails and writes recovery file."""
        manifest = make_manifest()

        # Create a gap: [] to [2], then [3] to [] (missing [2] to [3])
        path_ranges = [
            {"start_bound": [], "end_bound": [2]},
            {"start_bound": [3], "end_bound": []},
        ]
        cert = build_cert("placeholder", path_ranges=path_ranges)
        cert_path, manifest_path = write_files(manifest, cert)

        recovery_file = os.path.join(str(tmp_path), "recovery_work_units.json")
        if os.path.exists(recovery_file):
            os.remove(recovery_file)

        from verify_cert import verify_telemetry_paths

        with pytest.raises(SystemExit) as exc_info:
            # We want to run the verify_telemetry_paths call
            verify_telemetry_paths([cert], recovery_output_path=recovery_file)
        assert exc_info.value.code != 0

        # Verify recovery file exists and contains the correct gap: start [2] -> end [3]
        assert os.path.exists(recovery_file)
        with open(recovery_file) as f:
            gaps = json.load(f)
        assert len(gaps) == 1
        assert gaps[0]["start_bound"] == [2]
        assert gaps[0]["end_bound"] == [3]

    def test_path_ranges_multiple_gaps(self, tmp_path):
        """Test detection of multiple gaps in the path chain."""
        # [2] to [3] is missing, [4] to [] is missing
        path_ranges = [
            {"start_bound": [], "end_bound": [2]},
            {"start_bound": [3], "end_bound": [4]},
        ]
        cert = build_cert("placeholder", path_ranges=path_ranges)

        recovery_file = os.path.join(str(tmp_path), "recovery_work_units.json")
        if os.path.exists(recovery_file):
            os.remove(recovery_file)

        from verify_cert import verify_telemetry_paths

        with pytest.raises(SystemExit):
            verify_telemetry_paths([cert], recovery_output_path=recovery_file)

        assert os.path.exists(recovery_file)
        with open(recovery_file) as f:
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

        import verification_lib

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
        import verification_lib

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
        if "math_interruptions" in tel:
            map_obj["math_interruptions"] = tel["math_interruptions"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

        # Check it passes first
        import verification_lib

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
        cert["telemetry"]["total_branches_searched"] = (
            18446744073709551616  # 2^64 (exceeds u64 limit)
        )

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
        if "math_interruptions" in tel:
            map_obj["math_interruptions"] = tel["math_interruptions"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex

        import verification_lib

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
        if "math_interruptions" in tel:
            map_obj["math_interruptions"] = tel["math_interruptions"]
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
