"""
Shared CLI Error Handling and Input Loading Helpers
===================================================

Provides a lightweight exception type (`CLIInputError`), safe environment
variable loading wrapping `env_util.get_env_var`, safe JSON file loading,
and a top-level CLI runner that reports actionable diagnostics to `stderr`
and exits with status 1 without printing raw tracebacks.
"""

from __future__ import annotations

import json
import os
import sys
from collections.abc import Callable
from typing import Any, TextIO

import env_util

EXIT_SUCCESS = 0
EXIT_RUNTIME_IO_ERROR = 1
EXIT_CONFIG_ERROR = 2
EXIT_MANIFEST_ERROR = 3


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
        with open(path_str, "r", encoding="utf-8") as handle:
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


def emit_json_result(payload: dict[str, Any], *, stream: TextIO | None = None) -> None:
    """Serialize a structured CLI result as a single JSON document."""
    target = stream if stream is not None else sys.stdout
    print(json.dumps(payload, indent=2), file=target)


def run_cli(
    main_fn: Callable[[], int | None],
    *,
    json_mode: bool = False,
    tool: str | None = None,
) -> None:
    """
    Execute a CLI entrypoint function.

    In default text mode (`json_mode=False`), catches `CLIInputError`, prints
    the diagnostic to `sys.stderr`, and exits with status 1.
    In `json_mode=True`, emits a structured JSON error payload to `sys.stdout`
    and exits with `exc.exit_code`.
    Unexpected internal exceptions are intentionally propagated.
    """
    try:
        exit_code = main_fn()
    except CLIInputError as exc:
        if json_mode:
            payload: dict[str, Any] = {
                "status": "error",
                "tool": tool or os.path.basename(sys.argv[0]) or "cli",
                "exit_code": exc.exit_code,
                "error_code": exc.error_code,
                "message": exc.message,
                "diagnostics": [exc.message],
            }
            if exc.hint:
                payload["hint"] = exc.hint
            emit_json_result(payload)
            sys.exit(exc.exit_code)
        print(str(exc), file=sys.stderr)
        sys.exit(EXIT_RUNTIME_IO_ERROR)

    if isinstance(exit_code, int) and exit_code != EXIT_SUCCESS:
        sys.exit(exit_code)
