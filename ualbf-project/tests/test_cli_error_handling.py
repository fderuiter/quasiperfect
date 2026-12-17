"""Negative CLI and unit tests for shared Python CLI error handling."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

import cli_util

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
        monkeypatch.setenv("UALBF_MAX_CERT_SIZE_MB", "not-a-float")
        with pytest.raises(cli_util.CLIInputError) as exc_info:
            cli_util.get_env_var("UALBF_MAX_CERT_SIZE_MB", 10.0)
        message = str(exc_info.value)
        assert "UALBF_MAX_CERT_SIZE_MB" in message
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

    def test_exit_code_constants(self) -> None:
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

    def test_reference_search_help_includes_exit_codes(self) -> None:
        proc = _run_script("reference_search.py", ["--help"])
        assert proc.returncode == 0
        assert "Exit codes" in proc.stdout
