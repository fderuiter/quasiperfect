"""Negative CLI and unit tests for shared Python CLI error handling."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

import cli_util
import verify_cert
import verify_metadata

PROJECT_DIR = Path(__file__).resolve().parent.parent


def _run_script(
    script_name: str,
    args: list[str],
    *,
    env_overrides: dict[str, str] | None = None,
    cwd: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if env_overrides:
        env.update(env_overrides)
    return subprocess.run(
        [sys.executable, str(PROJECT_DIR / script_name), *args],
        cwd=str(cwd or PROJECT_DIR),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class TestCliUtil:
    def test_get_env_var_wraps_value_error(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv("UALBF_MIN_RIGOR", "not-a-float")
        with pytest.raises(cli_util.CLIInputError) as exc_info:
            cli_util.get_env_var("UALBF_MIN_RIGOR", 0.0)
        message = str(exc_info.value)
        assert "UALBF_MIN_RIGOR" in message
        assert "not-a-float" in message

    def test_load_json_file_missing_file(self, tmp_path: Path) -> None:
        missing = tmp_path / "missing.json"
        with pytest.raises(cli_util.CLIInputError) as exc_info:
            cli_util.load_json_file(missing, description="test manifest")
        assert str(missing) in str(exc_info.value)
        assert "not found" in str(exc_info.value)

    def test_load_json_file_malformed_json(self, tmp_path: Path) -> None:
        bad = tmp_path / "bad.json"
        bad.write_text("{not valid json", encoding="utf-8")
        with pytest.raises(cli_util.CLIInputError) as exc_info:
            cli_util.load_json_file(bad, description="test manifest")
        message = str(exc_info.value)
        assert str(bad) in message
        assert "Malformed JSON" in message

    def test_load_json_file_requires_object(self, tmp_path: Path) -> None:
        arr = tmp_path / "array.json"
        arr.write_text("[1, 2, 3]", encoding="utf-8")
        with pytest.raises(cli_util.CLIInputError) as exc_info:
            cli_util.load_json_file(
                arr, description="test manifest", require_object=True
            )
        assert "Expected a JSON object" in str(exc_info.value)

    def test_run_cli_prints_stderr_and_exits_one(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        def failing_main() -> None:
            raise cli_util.CLIInputError("ERROR: bad input", hint="fix it")

        with pytest.raises(SystemExit) as exc_info:
            cli_util.run_cli(failing_main)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "ERROR: bad input" in captured.err
        assert "Hint: fix it" in captured.err
        assert "Traceback" not in captured.err

    def test_run_cli_does_not_suppress_unexpected_bugs(self) -> None:
        def buggy_main() -> None:
            raise RuntimeError("internal bug")

        with pytest.raises(RuntimeError, match="internal bug"):
            cli_util.run_cli(buggy_main)

    def test_exit_code_constants_match_rust_startup(self) -> None:
        assert cli_util.EXIT_SUCCESS == 0
        assert cli_util.EXIT_RUNTIME_IO_ERROR == 1
        assert cli_util.EXIT_CONFIG_ERROR == 2
        assert cli_util.EXIT_MANIFEST_ERROR == 3

    def test_run_cli_json_mode_emits_json_and_typed_exit_code(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        def failing_main() -> None:
            raise cli_util.CLIInputError(
                "ERROR: invalid manifest",
                hint="regenerate manifest",
                error_code="manifest_error",
                exit_code=cli_util.EXIT_MANIFEST_ERROR,
            )

        with pytest.raises(SystemExit) as exc_info:
            cli_util.run_cli(failing_main, json_mode=True, tool="test_tool")
        assert exc_info.value.code == cli_util.EXIT_MANIFEST_ERROR
        captured = capsys.readouterr()
        assert captured.err == ""
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "test_tool"
        assert payload["mode"] == "default"
        assert payload["exit_code"] == cli_util.EXIT_MANIFEST_ERROR
        assert payload["summary"] == {}
        assert payload["error_code"] == "manifest_error"
        assert payload["message"] == "ERROR: invalid manifest"
        assert payload["hint"] == "regenerate manifest"
        assert payload["diagnostics"] == ["ERROR: invalid manifest"]

    def test_build_json_envelope_success_and_error(self) -> None:
        ok_payload = cli_util.build_json_envelope(
            tool="sample",
            mode="check",
            exit_code=cli_util.EXIT_SUCCESS,
            summary={"count": 3},
            diagnostics=[],
            extra={"legacy_flag": True},
        )
        assert ok_payload == {
            "status": "ok",
            "tool": "sample",
            "mode": "check",
            "exit_code": 0,
            "summary": {"count": 3},
            "diagnostics": [],
            "legacy_flag": True,
        }

        err_payload = cli_util.build_json_envelope(
            tool="sample",
            mode="check",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
            summary={"count": 0},
            diagnostics=["ERROR: bad config"],
            hint="Fix the config",
        )
        assert err_payload["status"] == "error"
        assert err_payload["tool"] == "sample"
        assert err_payload["mode"] == "check"
        assert err_payload["exit_code"] == 2
        assert err_payload["summary"] == {"count": 0}
        assert err_payload["diagnostics"] == ["ERROR: bad config"]
        assert err_payload["error_code"] == "config_error"
        assert err_payload["message"] == "ERROR: bad config"
        assert err_payload["hint"] == "Fix the config"

    def test_cli_help_includes_shared_exit_code_table_and_check_docs(self) -> None:
        for script_name in ("auditor.py", "verify_cert.py"):
            proc = _run_script(script_name, ["--help"])
            assert proc.returncode == 0
            for code in ("0", "1", "2", "3"):
                assert f"  {code}  " in proc.stdout
            assert "Exit codes" in proc.stdout

        auditor_help = _run_script("auditor.py", ["--help"]).stdout
        assert "--check" in auditor_help
        assert "--json" in auditor_help
        assert "2" in auditor_help and "3" in auditor_help

    def test_has_json_flag_respects_double_dash_separator(self) -> None:
        assert cli_util.has_json_flag(["--json"]) is True
        assert cli_util.has_json_flag(["--check", "--json", "--bad"]) is True
        assert cli_util.has_json_flag(["--check"]) is False
        assert cli_util.has_json_flag(["--", "--json"]) is False
        assert cli_util.has_json_flag(["--json", "--", "positional"]) is True

    def test_json_aware_argument_parser_converts_errors_in_json_mode(self) -> None:
        parser = cli_util.JSONAwareArgumentParser(prog="sample_cli")
        parser.add_argument("--json", action="store_true")
        parser.add_argument("--count", type=int)

        with pytest.raises(cli_util.CLIInputError) as exc_info:
            parser.parse_args(["--json", "--count", "notanint"])
        assert exc_info.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert exc_info.value.error_code == "config_error"
        assert "invalid int value" in exc_info.value.message
        assert exc_info.value.hint and "--help" in exc_info.value.hint

        with pytest.raises(SystemExit) as text_exc:
            parser.parse_args(["--count", "notanint"])
        assert text_exc.value.code == 2

    def test_run_cli_json_mode_catches_oserror_and_exits_one(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        def io_failing_main() -> None:
            raise PermissionError(13, "Permission denied", "proof_manifest.json")

        with pytest.raises(SystemExit) as exc_info:
            cli_util.run_cli(io_failing_main, json_mode=True, tool="test_tool")
        assert exc_info.value.code == cli_util.EXIT_RUNTIME_IO_ERROR
        captured = capsys.readouterr()
        assert captured.err == ""
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "test_tool"
        assert payload["exit_code"] == cli_util.EXIT_RUNTIME_IO_ERROR
        assert payload["error_code"] == "io_error"
        assert "Permission denied" in payload["message"]
        assert payload["hint"]
        assert payload["diagnostics"] == [payload["message"]]

    def test_run_cli_json_mode_catches_unexpected_exception_and_exits_one(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        def buggy_main() -> None:
            raise RuntimeError("unexpected internal boom")

        with pytest.raises(SystemExit) as exc_info:
            cli_util.run_cli(buggy_main, json_mode=True, tool="test_tool")
        assert exc_info.value.code == cli_util.EXIT_RUNTIME_IO_ERROR
        captured = capsys.readouterr()
        assert captured.err == ""
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "test_tool"
        assert payload["exit_code"] == cli_util.EXIT_RUNTIME_IO_ERROR
        assert payload["error_code"] == "runtime_error"
        assert "RuntimeError" in payload["message"]
        assert "unexpected internal boom" in payload["message"]
        assert payload["hint"]
        assert payload["diagnostics"] == [payload["message"]]

    def test_auditor_json_check_unreadable_manifest_emits_json_and_exits_one(
        self, tmp_path: Path
    ) -> None:
        manifest = tmp_path / "proof_manifest.json"
        manifest.write_text("{}", encoding="utf-8")
        manifest.chmod(0o000)
        try:
            proc = _run_script(
                "auditor.py",
                ["--json", "--check", "--repo-root", str(tmp_path)],
                cwd=tmp_path,
            )
        finally:
            manifest.chmod(0o644)

        assert proc.returncode == cli_util.EXIT_RUNTIME_IO_ERROR
        assert "Traceback" not in proc.stderr
        payload = json.loads(proc.stdout)
        assert payload["status"] == "error"
        assert payload["tool"] == "auditor"
        assert payload["mode"] == "check"
        assert payload["check_mode"] is True
        assert payload["exit_code"] == cli_util.EXIT_RUNTIME_IO_ERROR
        assert payload["error_code"] == "io_error"
        assert "proof_manifest.json" in payload["message"]
        assert isinstance(payload["failure_categories"], dict)
        assert "io_error" in payload["failure_categories"]


class TestVerifyCertNegativeCli:
    def test_help_succeeds_without_import_time_env_failure(self) -> None:
        proc = _run_script(
            "verify_cert.py",
            ["--help"],
            env_overrides={"UALBF_MIN_RIGOR": "abc"},
        )
        assert proc.returncode == 0
        assert "Traceback" not in proc.stderr

    def test_invalid_min_rigor_env_exits_cleanly(self, tmp_path: Path) -> None:
        cert_path = tmp_path / "cert.json"
        cert_path.write_text("{}", encoding="utf-8")
        proc = _run_script(
            "verify_cert.py",
            ["--cert", str(cert_path)],
            env_overrides={"UALBF_MIN_RIGOR": "abc"},
        )
        assert proc.returncode == 1
        assert "UALBF_MIN_RIGOR" in proc.stderr
        assert "abc" in proc.stderr
        assert "Traceback" not in proc.stderr

    def test_invalid_min_rigor_env_json_mode_exits_two(self, tmp_path: Path) -> None:
        cert_path = tmp_path / "cert.json"
        cert_path.write_text("{}", encoding="utf-8")
        proc = _run_script(
            "verify_cert.py",
            ["--cert", str(cert_path), "--json"],
            env_overrides={"UALBF_MIN_RIGOR": "abc"},
        )
        assert proc.returncode == 2
        assert "Traceback" not in proc.stderr
        payload = json.loads(proc.stdout)
        assert payload["status"] == "error"
        assert payload["tool"] == "verify_cert"
        assert payload["exit_code"] == 2
        assert any("UALBF_MIN_RIGOR" in d for d in payload["diagnostics"])

    def test_invalid_allow_missing_sources_env_exits_cleanly(
        self, tmp_path: Path
    ) -> None:
        cert_path = tmp_path / "cert.json"
        cert_path.write_text("{}", encoding="utf-8")
        proc = _run_script(
            "verify_cert.py",
            ["--cert", str(cert_path)],
            env_overrides={"UALBF_ALLOW_MISSING_SOURCES": "definitely-not-bool"},
        )
        assert proc.returncode == 1
        assert "UALBF_ALLOW_MISSING_SOURCES" in proc.stderr
        assert "Traceback" not in proc.stderr

    def test_empty_cert_directory_rejected_cleanly(self, tmp_path: Path) -> None:
        empty_dir = tmp_path / "empty_certs"
        empty_dir.mkdir()
        proc = _run_script("verify_cert.py", ["--cert", str(empty_dir)])
        assert proc.returncode == 1
        assert "No .json certificate files found" in proc.stderr
        assert str(empty_dir) in proc.stderr
        assert "Traceback" not in proc.stderr

    def test_malformed_meta_certificate_cli_exits_cleanly(self, tmp_path: Path) -> None:
        bad_meta = tmp_path / "bad_meta_certificate.json"
        bad_meta.write_text('{"node_certificates": [', encoding="utf-8")
        proc = _run_script("verify_cert.py", ["--cert", str(bad_meta)])
        assert proc.returncode == 1
        assert str(bad_meta) in proc.stderr
        assert "JSON" in proc.stderr
        assert "Traceback" not in proc.stderr

    def test_verify_meta_certificate_malformed_json_file(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        bad_meta = tmp_path / "broken_meta.json"
        bad_meta.write_text("{broken", encoding="utf-8")
        with pytest.raises(SystemExit) as exc_info:
            verify_cert.verify_meta_certificate(
                str(bad_meta), str(PROJECT_DIR / "proof_manifest.json")
            )
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert str(bad_meta) in captured.err
        assert "Malformed JSON" in captured.err

    def test_verify_meta_certificate_malformed_nested_node_file(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        bad_node = tmp_path / "broken_node.json"
        bad_node.write_text("{broken_node", encoding="utf-8")
        with pytest.raises(SystemExit) as exc_info:
            verify_cert.verify_meta_certificate(
                {"node_certificates": [str(bad_node)]},
                str(PROJECT_DIR / "proof_manifest.json"),
            )
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert str(bad_node) in captured.err
        assert "Malformed JSON" in captured.err


def _make_minimal_metadata_workspace(tmp_path: Path) -> tuple[Path, Path]:
    """Create a minimal repo_root/ualbf-project layout for verify_metadata tests."""
    repo_root = tmp_path / "repo"
    base_dir = repo_root / "ualbf-project"
    base_dir.mkdir(parents=True)

    (repo_root / "README.md").write_text("Search toward 10⁴⁵\n", encoding="utf-8")
    (repo_root / "docs_manifest.json").write_text(
        json.dumps(
            {
                "README.md": "authoritative",
                "ualbf-project/lean4-proofs/README.md": "authoritative",
                "ualbf-project/rust-engine/README.md": "authoritative",
            }
        ),
        encoding="utf-8",
    )
    (base_dir / "bounds_manifest.json").write_text(
        json.dumps(
            {
                "search_bounds": {
                    "target_max_log10": {"value": 45},
                }
            }
        ),
        encoding="utf-8",
    )
    (base_dir / "metadata_manifest.json").write_text(
        json.dumps(
            {
                "documents": [],
                "hardcoded_metrics": [],
                "parameter_mappings": {},
            }
        ),
        encoding="utf-8",
    )
    return repo_root, base_dir


class TestVerifyMetadataNegativeCli:
    def test_malformed_metadata_manifest(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        _, base_dir = _make_minimal_metadata_workspace(tmp_path)
        manifest_path = base_dir / "metadata_manifest.json"
        manifest_path.write_text("{invalid json", encoding="utf-8")

        with pytest.raises(SystemExit) as exc_info:
            verify_metadata.main(base_dir=str(base_dir))
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert str(manifest_path) in captured.err
        assert "Malformed JSON" in captured.err
        assert "Traceback" not in captured.err

    def test_malformed_metric_source_manifest(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        _, base_dir = _make_minimal_metadata_workspace(tmp_path)
        doc_path = base_dir / "doc.md"
        doc_path.write_text("value=42\n", encoding="utf-8")
        source_path = base_dir / "metric_source.json"
        source_path.write_text("{bad metric json", encoding="utf-8")
        (base_dir / "metadata_manifest.json").write_text(
            json.dumps(
                {
                    "documents": [],
                    "hardcoded_metrics": [
                        {
                            "file": "doc.md",
                            "checks": [
                                {
                                    "regex": r"value=(\d+)",
                                    "source": "metric_source.json",
                                    "json_path": "metric.value",
                                }
                            ],
                        }
                    ],
                    "parameter_mappings": {},
                }
            ),
            encoding="utf-8",
        )

        with pytest.raises(SystemExit) as exc_info:
            verify_metadata.main(base_dir=str(base_dir))
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert str(source_path) in captured.err
        assert "Malformed JSON" in captured.err
        assert "Traceback" not in captured.err

    def test_malformed_bounds_manifest(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        _, base_dir = _make_minimal_metadata_workspace(tmp_path)
        bounds_path = base_dir / "bounds_manifest.json"
        bounds_path.write_text("{bad bounds", encoding="utf-8")

        with pytest.raises(SystemExit) as exc_info:
            verify_metadata.main(base_dir=str(base_dir))
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert str(bounds_path) in captured.err
        assert "Malformed JSON" in captured.err
        assert "Traceback" not in captured.err

    def test_malformed_docs_manifest(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        repo_root, base_dir = _make_minimal_metadata_workspace(tmp_path)
        docs_path = repo_root / "docs_manifest.json"
        docs_path.write_text("{bad docs", encoding="utf-8")

        with pytest.raises(SystemExit) as exc_info:
            verify_metadata.main(base_dir=str(base_dir))
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert str(docs_path) in captured.err
        assert "Malformed JSON" in captured.err
        assert "Traceback" not in captured.err

    def test_missing_target_max_log10_key_reports_key_path(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        _, base_dir = _make_minimal_metadata_workspace(tmp_path)
        bounds_path = base_dir / "bounds_manifest.json"
        bounds_path.write_text(json.dumps({"search_bounds": {}}), encoding="utf-8")

        with pytest.raises(SystemExit) as exc_info:
            verify_metadata.main(base_dir=str(base_dir))
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "search_bounds.target_max_log10.value" in captured.err
        assert str(bounds_path) in captured.err
        assert "Traceback" not in captured.err

    def test_missing_search_bounds_key_reports_key_path(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[str]
    ) -> None:
        _, base_dir = _make_minimal_metadata_workspace(tmp_path)
        bounds_path = base_dir / "bounds_manifest.json"
        bounds_path.write_text(json.dumps({}), encoding="utf-8")

        with pytest.raises(SystemExit) as exc_info:
            verify_metadata.main(base_dir=str(base_dir))
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "search_bounds" in captured.err
        assert str(bounds_path) in captured.err
        assert "Traceback" not in captured.err
