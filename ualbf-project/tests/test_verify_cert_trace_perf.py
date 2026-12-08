"""Regression tests for single-pass trace canonicalization and manifest reuse."""

import builtins
import hashlib
import json
import os
import sys
from unittest import mock

from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # type: ignore
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # type: ignore
    Encoding,
    PublicFormat,
)
import pytest

import cert_util
import verify_cert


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
