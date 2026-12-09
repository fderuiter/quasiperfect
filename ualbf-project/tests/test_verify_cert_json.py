"""Tests for verify_cert.py --json mode, clean stdout separation, and typed exit codes."""

import hashlib
import json
import os
import subprocess
import sys

import pytest
from verify_cert_helpers import build_cert, make_manifest, write_files

import verifier_lib.cli as verifier_cli
from verify_cert import canonicalize_trace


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
        assert payload["error_code"] == "input_error"
        assert "No .json certificate files found" in payload["message"]
        assert payload["hint"]
        assert any(
            "No .json certificate files found" in d for d in payload["diagnostics"]
        )

    def test_json_mode_standalone_proof_tree_scopes_summary_and_emits_error_fields(
        self, tmp_path
    ):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        missing_tree = str(tmp_path / "nonexistent.json")
        proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--json",
                "--proof-tree",
                missing_tree,
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0
        payload = json.loads(proc.stdout)
        assert payload["status"] == "error"
        assert payload["tool"] == "verify_cert"
        assert payload["mode"] == "proof_tree"
        assert payload["exit_code"] == proc.returncode
        assert isinstance(payload["error_code"], str) and payload["error_code"]
        assert isinstance(payload["message"], str) and payload["message"]
        assert isinstance(payload["diagnostics"], list) and payload["diagnostics"]
        assert payload["summary"] == {"proof_tree_path": missing_tree}
        assert "manifest_path" not in payload["summary"]
        assert "trace_paths" not in payload["summary"]
        assert "sidecar_path" not in payload["summary"]

    @pytest.mark.parametrize(
        "bad_args,expected_fragment",
        [
            (["--json", "--min-rigor", "notanumber"], "invalid float value"),
            (["--json", "--cert"], "expected at least one argument"),
        ],
    )
    def test_json_mode_parse_errors_emit_json_and_exit_2(
        self, tmp_path, bad_args, expected_fragment
    ):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        proc = subprocess.run(
            [sys.executable, verify_cert_script, *bad_args],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 2
        assert proc.stderr == ""
        payload = json.loads(proc.stdout)
        assert payload["status"] == "error"
        assert payload["tool"] == "verify_cert"
        assert payload["exit_code"] == 2
        assert payload["error_code"] == "config_error"
        assert expected_fragment in payload["message"].lower()
        assert payload["hint"]
        assert isinstance(payload["diagnostics"], list) and payload["diagnostics"]
        assert list(tmp_path.iterdir()) == []

    @pytest.mark.parametrize(
        "exc_to_raise,expected_error_code,expected_fragment",
        [
            (
                PermissionError(13, "Permission denied", "proof_manifest.json"),
                "io_error",
                "Permission denied",
            ),
            (
                RuntimeError("unexpected verification crash"),
                "runtime_error",
                "unexpected verification crash",
            ),
        ],
    )
    def test_json_mode_unexpected_errors_emit_json_and_exit_1(
        self,
        monkeypatch,
        capsys,
        exc_to_raise,
        expected_error_code,
        expected_fragment,
    ):
        def raise_exc(*args, **kwargs):
            raise exc_to_raise

        monkeypatch.setattr(verifier_cli, "_execute_verify_cli", raise_exc)

        with pytest.raises(SystemExit) as exc_info:
            verifier_cli.main(["--json", "--cert", "dummy.json"])

        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert captured.err == ""
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "verify_cert"
        assert payload["exit_code"] == 1
        assert payload["error_code"] == expected_error_code
        assert expected_fragment in payload["message"]
        assert payload["hint"]
        assert isinstance(payload["diagnostics"], list) and payload["diagnostics"]
