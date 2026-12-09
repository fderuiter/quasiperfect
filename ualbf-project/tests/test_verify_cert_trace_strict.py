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
    verify_meta_certificate_traces,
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
            {
                "work_unit_id": 0,
                "step_index": 3,
                "reason": "omitted_tail_raycast",
                "event_kind": "diagnostic",
                "verification_status": "diagnostic: handed off to omitted-tail ray casting (non-pruning)",
                "n_l": "9",
                "s_l": "13",
                "factors": [3],
            },
        ]
        trace_path, digest = self._write_trace(tmp_path, valid_records)
        verify_trace_file({"telemetry": {"trace_hash": digest}}, trace_path)
        out = capsys.readouterr().out
        assert "4 records, 3 diagnostic" in out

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
            "math_interruptions": tel["math_interruptions"],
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

    def _make_signed_meta_leaf(
        self, private_key, pub_hex, manifest, manifest_hash, path_ranges, trace_hash
    ):
        leaf = build_cert(
            manifest["bounds_manifest_hash"],
            target_min_log10=35,
            target_max_log10=37,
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
            "math_interruptions": tel["math_interruptions"],
        }
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        leaf["signature"] = private_key.sign(payload.encode("utf-8")).hex()
        leaf["public_key"] = pub_hex
        return leaf

    def test_meta_certificate_cli_rejects_empty_leaf_trace_hash_and_missing_trace(
        self, tmp_path
    ):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        manifest = make_manifest(
            theorems=[
                {
                    "name": "UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
                    "file": "UALBF/QPN/AbundancyBound.lean",
                    "status": "proven",
                    "checksum": "x",
                }
            ]
        )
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

        # Case 1: leaf with empty trace_hash must fail
        leaf_empty = self._make_signed_meta_leaf(
            private_key,
            pub_hex,
            manifest,
            manifest_hash,
            [{"start_bound": [], "end_bound": []}],
            "",
        )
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
        leaf_valid = self._make_signed_meta_leaf(
            private_key,
            pub_hex,
            manifest,
            manifest_hash,
            [{"start_bound": [], "end_bound": []}],
            digest,
        )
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
        assert proc_ok.returncode == 0, (
            f"stdout:\n{proc_ok.stdout}\nstderr:\n{proc_ok.stderr}"
        )
        assert "meta-certificate leaf trace digest(s) verified." in proc_ok.stdout

    def test_meta_certificate_traces_rejects_unknown_lean_theorem_with_manifest(
        self, tmp_path, capsys
    ):
        manifest = make_manifest(
            theorems=[
                {
                    "name": "UALBF.QPN.AbundancyBound.abundancy_starvation_unconditional",
                    "file": "UALBF/QPN/AbundancyBound.lean",
                    "status": "proven",
                    "checksum": "x",
                }
            ]
        )
        manifest_path = tmp_path / "proof_manifest.json"
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")

        trace_path, digest = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "unconditional_starvation",
                    "event_kind": "prune",
                    "verification_status": "lean: UALBF.QPN.AbundancyBound.nonexistent_theorem",
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                    "max_allowed": 1,
                    "static_best_remaining": "27670116110564327424",
                    "lhs": "359711509437336256512",
                    "rhs": "332041393326771929088",
                }
            ],
            filename="unknown_thm_leaf.jsonl",
        )
        leaf = {"telemetry": {"trace_hash": digest}}
        with pytest.raises(SystemExit) as exc_info:
            verify_meta_certificate_traces(
                [leaf],
                [trace_path],
                allow_conditional_traces=False,
                manifest_path=str(manifest_path),
            )
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "nonexistent_theorem" in captured.out

    def test_meta_certificate_traces_accepts_proven_static_starvation_theorem(
        self, tmp_path, capsys
    ):
        manifest = make_manifest(
            theorems=[
                {
                    "name": "UALBF.QPN.AbundancyBound.abundancy_starvation_unconditional",
                    "file": "UALBF/QPN/AbundancyBound.lean",
                    "status": "proven",
                    "checksum": "x",
                }
            ]
        )
        manifest_path = tmp_path / "proof_manifest.json"
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")

        trace_path, digest = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "unconditional_starvation",
                    "event_kind": "prune",
                    "verification_status": (
                        "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_unconditional"
                    ),
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                    "max_allowed": 1,
                    "static_best_remaining": "27670116110564327424",
                    "lhs": "359711509437336256512",
                    "rhs": "332041393326771929088",
                }
            ],
            filename="proven_starvation_leaf.jsonl",
        )
        leaf = {"telemetry": {"trace_hash": digest}}
        verify_meta_certificate_traces(
            [leaf],
            [trace_path],
            allow_conditional_traces=False,
            manifest_path=str(manifest_path),
        )
        captured = capsys.readouterr()
        assert "All 1 meta-certificate leaf trace digest(s) verified." in captured.out

    def test_strict_trace_accepts_proven_omitted_tail_starvation_record(
        self, tmp_path, capsys
    ):
        manifest = make_manifest(
            theorems=[
                {
                    "name": (
                        "UALBF.QPN.AbundancyBound."
                        "abundancy_starvation_omitted_tail_unconditional"
                    ),
                    "file": "UALBF/QPN/AbundancyBound.lean",
                    "status": "proven",
                    "checksum": "x",
                }
            ]
        )
        manifest_path = tmp_path / "proof_manifest.json"
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")

        trace_path, digest = self._write_trace(
            tmp_path,
            [
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "omitted_tail_starvation",
                    "event_kind": "prune",
                    "verification_status": (
                        "lean: UALBF.QPN.AbundancyBound."
                        "abundancy_starvation_omitted_tail_unconditional"
                    ),
                    "n_l": "9",
                    "s_l": "13",
                    "factors": [3],
                    "k_tail": 2,
                    "lhs": "244551290448000000000",
                    "rhs": "332041393326771929088",
                }
            ],
            filename="omitted_tail_ok.jsonl",
        )
        verify_trace_file(
            {"telemetry": {"trace_hash": digest}},
            trace_path,
            allow_conditional_traces=False,
            manifest_path=str(manifest_path),
        )
        out = capsys.readouterr().out
        assert "1 records, 0 diagnostic" in out

    @pytest.mark.parametrize("missing_field", ["lhs", "rhs", "k_tail"])
    def test_strict_trace_rejects_omitted_tail_starvation_missing_witness(
        self, tmp_path, missing_field, capsys
    ):
        record = {
            "work_unit_id": 0,
            "step_index": 0,
            "reason": "omitted_tail_starvation",
            "event_kind": "prune",
            "verification_status": (
                "lean: UALBF.QPN.AbundancyBound."
                "abundancy_starvation_omitted_tail_unconditional"
            ),
            "n_l": "9",
            "s_l": "13",
            "factors": [3],
            "k_tail": 2,
            "lhs": "244551290448000000000",
            "rhs": "332041393326771929088",
        }
        del record[missing_field]
        trace_path, digest = self._write_trace(
            tmp_path, [record], filename=f"omitted_tail_missing_{missing_field}.jsonl"
        )
        with pytest.raises(SystemExit) as exc_info:
            verify_trace_file(
                {"telemetry": {"trace_hash": digest}},
                trace_path,
                allow_conditional_traces=False,
            )
        assert exc_info.value.code == 1
        assert (
            "missing omitted_tail_starvation witness fields" in capsys.readouterr().out
        )
