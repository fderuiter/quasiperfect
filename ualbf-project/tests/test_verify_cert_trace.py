"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib
import json
import os
import stat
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
    ensure_sidecar_validator_bin,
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
    verify_certificate,
    verify_telemetry_paths,
    verify_trace_file,
)


class TestSidecarLogVerification:
    def test_sidecar_log_digest_verification_pass(self, tmp_path, monkeypatch):
        monkeypatch.setenv(
            "UALBF_VALIDATOR_BIN", ensure_sidecar_validator_bin(tmp_path)
        )
        sidecar_file = tmp_path / "overflow_sidecar.log"
        p1, pow1 = 1000003, 30
        p2, pow2 = 1000033, 30
        sidecar_content = (
            json.dumps({"event": "overflow", "p": str(p1), "pow": pow1})
            + "\n"
            + json.dumps({"event": "overflow", "p": str(p2), "pow": pow2})
            + "\n"
        ).encode("utf-8")
        sidecar_file.write_bytes(sidecar_content)
        sidecar_digest = hashlib.sha256(sidecar_content).hexdigest()

        threshold = str(10**37)
        bundle = {
            "raw_sidecar_sha256": sidecar_digest,
            "entries": [
                {
                    "kind": "overflow",
                    "p": str(p),
                    "pow": pw,
                    "p_pow": str(p**pw),
                    "sigma_p_pow": str((p ** (pw + 1) - 1) // (p - 1)),
                    "threshold_bound": threshold,
                }
                for p, pw in [(p1, pow1), (p2, pow2)]
            ],
        }
        bundle_bytes = json.dumps(bundle).encode("utf-8")
        (tmp_path / "overflow_sidecar.log.resolution.json").write_bytes(bundle_bytes)
        bundle_digest = hashlib.sha256(bundle_bytes).hexdigest()

        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"]["sidecar_hash"] = sidecar_digest
        cert["telemetry"]["sidecar_resolution_hash"] = bundle_digest
        cert_path, manifest_path = write_files(manifest, cert)

        from verify_cert import verify_sidecar_file

        with open(cert_path, encoding="utf-8") as f:
            loaded_cert = json.load(f)

        # Re-verify sidecar file directly
        verify_sidecar_file(loaded_cert, str(sidecar_file))

    def test_non_empty_sidecar_missing_resolution_hash_fails(self, tmp_path):
        sidecar_file = tmp_path / "overflow_sidecar_no_res.log"
        sidecar_content = (
            json.dumps({"event": "overflow", "p": "1000003", "pow": 30}) + "\n"
        ).encode("utf-8")
        sidecar_file.write_bytes(sidecar_content)
        sidecar_digest = hashlib.sha256(sidecar_content).hexdigest()

        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"]["sidecar_hash"] = sidecar_digest
        cert_path, _ = write_files(manifest, cert)

        from verify_cert import verify_sidecar_file

        with open(cert_path, encoding="utf-8") as f:
            loaded_cert = json.load(f)

        with pytest.raises(SystemExit) as exc_info:
            verify_sidecar_file(loaded_cert, str(sidecar_file))
        assert exc_info.value.code != 0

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

        with open(cert_path, encoding="utf-8") as f:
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

        with open(cert_path, encoding="utf-8") as f:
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

            with open(cert_path, encoding="utf-8") as f:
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

            with open(cert_path, encoding="utf-8") as f:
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

            with open(cert_path, encoding="utf-8") as f:
                loaded_cert = json.load(f)

            with pytest.raises(SystemExit) as exc_info:
                verify_sidecar_file(loaded_cert, str(sidecar_file))
            assert exc_info.value.code != 0

    def test_sidecar_schema_validation_blank_lines_and_whitespace(
        self, tmp_path, monkeypatch
    ):
        from verify_cert import verify_sidecar_file

        monkeypatch.setenv(
            "UALBF_VALIDATOR_BIN", ensure_sidecar_validator_bin(tmp_path)
        )

        p1, pow1 = 1000003, 30
        p2, pow2 = 1000033, 30
        rec1 = json.dumps({"event": "overflow", "p": str(p1), "pow": pow1})
        rec2 = json.dumps({"event": "overflow", "p": str(p2), "pow": pow2})
        valid_content = f"\n\n  {rec1}  \n{rec2}\n\n  \n".encode()
        sidecar_file = tmp_path / "overflow_sidecar_valid.log"
        sidecar_file.write_bytes(valid_content)
        digest = hashlib.sha256(valid_content).hexdigest()

        threshold = str(10**37)
        bundle = {
            "raw_sidecar_sha256": digest,
            "entries": [
                {
                    "kind": "overflow",
                    "p": str(p),
                    "pow": pw,
                    "p_pow": str(p**pw),
                    "sigma_p_pow": str((p ** (pw + 1) - 1) // (p - 1)),
                    "threshold_bound": threshold,
                }
                for p, pw in [(p1, pow1), (p2, pow2)]
            ],
        }
        bundle_bytes = json.dumps(bundle).encode("utf-8")
        (tmp_path / "overflow_sidecar_valid.log.resolution.json").write_bytes(
            bundle_bytes
        )
        bundle_digest = hashlib.sha256(bundle_bytes).hexdigest()

        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"]["sidecar_hash"] = digest
        cert["telemetry"]["sidecar_resolution_hash"] = bundle_digest
        cert_path, manifest_path = write_files(manifest, cert)

        with open(cert_path, encoding="utf-8") as f:
            loaded_cert = json.load(f)

        # Should pass without SystemExit
        verify_sidecar_file(loaded_cert, str(sidecar_file))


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
    with open(trace_path, encoding="utf-8") as f:
        content = f.read()
    assert content == uncanonical_text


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

            with open(trace_path, encoding="utf-8") as f:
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

            with open(trace_path, encoding="utf-8") as f:
                assert f.read() == raw_content
        finally:
            os.chmod(trace_path, stat.S_IRUSR | stat.S_IWUSR)
