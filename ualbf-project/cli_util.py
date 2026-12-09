"""
Shared CLI Error Handling and Input Loading Helpers
===================================================

Provides a lightweight exception type (`CLIInputError`), safe environment
variable loading wrapping `env_util.get_env_var`, safe JSON file loading,
and a top-level CLI runner that reports actionable diagnostics to `stderr`
and exits with status 1 without printing raw tracebacks.
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import sys
from collections.abc import Callable, Iterator, Sequence
from typing import Any, NoReturn, TextIO

import env_util

EXIT_SUCCESS = 0
EXIT_RUNTIME_IO_ERROR = 1
EXIT_CONFIG_ERROR = 2
EXIT_MANIFEST_ERROR = 3


def has_json_flag(argv: Sequence[str] | None = None) -> bool:
    """Return True if '--json' appears in raw CLI tokens before '--'."""
    tokens = sys.argv[1:] if argv is None else argv
    for token in tokens:
        if token == "--":
            break
        if token == "--json":
            return True
    return False


class CLIInputError(Exception):
    """Actionable CLI input, environment, filesystem, or JSON parsing error."""

    def __init__(
        self,
        message: str,
        hint: str | None = None,
        *,
        error_code: str = "input_error",
        exit_code: int = EXIT_CONFIG_ERROR,
    ) -> None:
        self.message = message
        self.hint = hint
        self.error_code = error_code
        self.exit_code = exit_code
        full_message = f"{message}\nHint: {hint}" if hint else message
        super().__init__(full_message)


class JSONAwareArgumentParser(argparse.ArgumentParser):
    """ArgumentParser that converts parse errors into CLIInputError in --json mode."""

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self._json_mode_active = False

    @contextlib.contextmanager
    def _json_parse_context(self, args: Sequence[str] | None) -> Iterator[None]:
        prev = self._json_mode_active
        self._json_mode_active = has_json_flag(args)
        try:
            yield
        finally:
            self._json_mode_active = prev

    def parse_args(  # type: ignore[override]
        self,
        args: Sequence[str] | None = None,
        namespace: argparse.Namespace | None = None,
    ) -> argparse.Namespace:
        with self._json_parse_context(args):
            return super().parse_args(args=args, namespace=namespace)

    def parse_known_args(  # type: ignore[override]
        self,
        args: Sequence[str] | None = None,
        namespace: argparse.Namespace | None = None,
    ) -> tuple[argparse.Namespace, list[str]]:
        with self._json_parse_context(args):
            return super().parse_known_args(args=args, namespace=namespace)

    def error(self, message: str) -> NoReturn:
        if self._json_mode_active:
            raise CLIInputError(
                f"ERROR: {message}",
                hint=f"Run '{self.prog} --help' to inspect valid CLI flags and arguments.",
                error_code="config_error",
                exit_code=EXIT_CONFIG_ERROR,
            )
        super().error(message)


def get_env_var(name: str, default: Any = None) -> Any:
    """
    Safely retrieve and validate a typed environment variable via `env_util.get_env_var`.

    Converts environment parsing and manifest loading failures into `CLIInputError`
    while leaving `env_util.get_env_var`'s library-level exception contract unchanged.
    """
    try:
        return env_util.get_env_var(name, default=default)
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        raise CLIInputError(
            f"ERROR: {exc}",
            hint=f"Check environment variable '{name}' and ensure it matches env_manifest.json.",
            error_code="config_error",
            exit_code=EXIT_CONFIG_ERROR,
        ) from exc


def load_json_file(
    path: str | os.PathLike[str],
    description: str = "JSON file",
    *,
    require_object: bool = False,
) -> Any:
    """
    Safely load and parse a JSON file from disk.

    Raises `CLIInputError` with the file path and error details on missing files,
    I/O failures, UTF-8 decoding errors, malformed JSON, or non-object payloads
    when `require_object=True`.
    """
    path_str = os.fspath(path)
    try:
        with open(path_str, encoding="utf-8") as handle:
            data = json.load(handle)
    except FileNotFoundError as exc:
        raise CLIInputError(f"ERROR: {description} not found: '{path_str}'.") from exc
    except OSError as exc:
        raise CLIInputError(
            f"ERROR: Failed to read {description} '{path_str}': {exc}"
        ) from exc
    except UnicodeDecodeError as exc:
        raise CLIInputError(
            f"ERROR: Failed to decode {description} '{path_str}' as UTF-8: {exc}"
        ) from exc
    except json.JSONDecodeError as exc:
        raise CLIInputError(
            f"ERROR: Malformed JSON in {description} '{path_str}' "
            f"(line {exc.lineno}, column {exc.colno}): {exc.msg}"
        ) from exc

    if require_object and not isinstance(data, dict):
        raise CLIInputError(
            f"ERROR: Expected a JSON object in {description} '{path_str}', "
            f"got {type(data).__name__}."
        )

    return data


def default_error_code_for_exit_code(exit_code: int) -> str:
    """Map a non-zero typed exit code to a default machine-readable error code."""
    if exit_code == EXIT_MANIFEST_ERROR:
        return "manifest_error"
    if exit_code == EXIT_CONFIG_ERROR:
        return "config_error"
    return "runtime_error"


def build_json_envelope(
    *,
    tool: str,
    mode: str,
    exit_code: int,
    summary: dict[str, Any] | None = None,
    diagnostics: list[str] | None = None,
    error_code: str | None = None,
    message: str | None = None,
    hint: str | None = None,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Build a unified structured JSON envelope shared across CLI tools."""
    is_error = exit_code != EXIT_SUCCESS
    diag_list = list(diagnostics) if diagnostics is not None else []
    payload: dict[str, Any] = {
        "status": "error" if is_error else "ok",
        "tool": tool,
        "mode": mode,
        "exit_code": exit_code,
        "summary": dict(summary) if summary is not None else {},
        "diagnostics": diag_list,
    }
    if is_error:
        payload["error_code"] = (
            error_code
            if error_code is not None
            else default_error_code_for_exit_code(exit_code)
        )
        payload["message"] = (
            message
            if message is not None
            else (
                diag_list[0]
                if diag_list
                else f"{tool} failed with exit code {exit_code}."
            )
        )
        if hint:
            payload["hint"] = hint
    else:
        if error_code is not None:
            payload["error_code"] = error_code
        if message is not None:
            payload["message"] = message
        if hint is not None:
            payload["hint"] = hint

    if extra:
        for key, value in extra.items():
            payload.setdefault(key, value)

    return payload


def format_exit_codes_epilog() -> str:
    """Return a shared, formatted exit-code table for CLI --help epilogs."""
    return (
        "Exit codes (typed in --json mode; default text mode exits 1 on failure):\n"
        f"  {EXIT_SUCCESS}  Success\n"
        f"  {EXIT_RUNTIME_IO_ERROR}  Runtime, I/O, or toolchain error (and all failures in text mode)\n"
        f"  {EXIT_CONFIG_ERROR}  Configuration, input, or policy error\n"
        f"  {EXIT_MANIFEST_ERROR}  Manifest integrity, drift, or formal verification failure"
    )


def emit_json_result(payload: dict[str, Any], *, stream: TextIO | None = None) -> None:
    """Serialize a structured CLI result as a single JSON document."""
    target = stream if stream is not None else sys.stdout
    print(json.dumps(payload, indent=2), file=target)


def run_cli(
    main_fn: Callable[[], int | None],
    *,
    json_mode: bool = False,
    tool: str | None = None,
    mode: str = "default",
    error_payload_builder: Callable[..., dict[str, Any]] | None = None,
) -> None:
    """
    Execute a CLI entrypoint function.

    In default text mode (`json_mode=False`), catches `CLIInputError`, prints
    the diagnostic to `sys.stderr`, and exits with status 1 while propagating
    unexpected internal exceptions.
    In `json_mode=True`, catches `CLIInputError`, `OSError`, and any other
    uncaught `Exception`, emits a structured JSON error payload to `sys.stdout`,
    and exits with the typed exit code (`exc.exit_code` for `CLIInputError`,
    or `EXIT_RUNTIME_IO_ERROR` for runtime/I/O errors).
    """

    def _emit_error(
        *,
        exit_code: int,
        error_code: str,
        message: str,
        hint: str | None,
        diagnostics: list[str],
    ) -> NoReturn:
        if error_payload_builder is not None:
            payload = error_payload_builder(
                exit_code=exit_code,
                error_code=error_code,
                message=message,
                hint=hint,
                diagnostics=diagnostics,
            )
        else:
            payload = build_json_envelope(
                tool=tool or os.path.basename(sys.argv[0]) or "cli",
                mode=mode,
                exit_code=exit_code,
                summary={},
                diagnostics=diagnostics,
                error_code=error_code,
                message=message,
                hint=hint,
            )
        emit_json_result(payload)
        sys.exit(exit_code)

    try:
        exit_code = main_fn()
    except CLIInputError as exc:
        if json_mode:
            _emit_error(
                exit_code=exc.exit_code,
                error_code=exc.error_code,
                message=exc.message,
                hint=exc.hint,
                diagnostics=[exc.message],
            )
        print(str(exc), file=sys.stderr)
        sys.exit(EXIT_RUNTIME_IO_ERROR)
    except OSError as exc:
        if not json_mode:
            raise
        msg = f"ERROR: Filesystem or I/O error: {exc}"
        _emit_error(
            exit_code=EXIT_RUNTIME_IO_ERROR,
            error_code="io_error",
            message=msg,
            hint="Check file permissions, paths, and available disk space, then retry.",
            diagnostics=[msg],
        )
    except Exception as exc:
        if not json_mode:
            raise
        msg = f"ERROR: Unexpected {type(exc).__name__}: {exc}"
        _emit_error(
            exit_code=EXIT_RUNTIME_IO_ERROR,
            error_code="runtime_error",
            message=msg,
            hint="Inspect the diagnostic message above and re-run without --json for a full traceback if needed.",
            diagnostics=[msg],
        )

    if isinstance(exit_code, int) and exit_code != EXIT_SUCCESS:
        sys.exit(exit_code)
