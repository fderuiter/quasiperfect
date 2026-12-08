"""Diagnostic extraction and typed exit-code classification for verify_cert --json."""

import cli_util


def _extract_diagnostics(
    stdout_text: str,
    stderr_text: str,
    exc: BaseException | None = None,
) -> list[str]:
    diagnostics: list[str] = []
    seen: set[str] = set()

    def _add(line: str) -> None:
        cleaned = line.strip()
        if cleaned and cleaned not in seen:
            seen.add(cleaned)
            diagnostics.append(cleaned)

    for raw_line in stderr_text.splitlines():
        _add(raw_line)

    for raw_line in stdout_text.splitlines():
        stripped = raw_line.strip()
        lower = stripped.lower()
        if lower.startswith(("error:", "warning:")) or (
            "mismatch" in lower and not stripped.startswith("✓")
        ):
            _add(stripped)

    if isinstance(exc, cli_util.CLIInputError):
        _add(exc.message)
        if exc.hint:
            _add(f"Hint: {exc.hint}")

    return diagnostics


def _classify_verify_cert_exit_code(
    diagnostics: list[str],
    exc: BaseException | None = None,
) -> int:
    if isinstance(exc, cli_util.CLIInputError):
        return exc.exit_code

    error_lines = [d for d in diagnostics if not d.lower().startswith("warning:")]
    target_lines = error_lines if error_lines else diagnostics
    joined = "\n".join(target_lines).lower()

    manifest_markers = (
        "manifest/logic hash mismatch",
        "extension hash mismatch",
        "bounds manifest hash mismatch",
        "manifest hash mismatch",
        "manifest_hash mismatch",
        "manifest file",
        "failed to parse manifest json",
        "manifest is tainted",
        "is unverified in manifest",
        "does not contain bounds_manifest_hash",
        "bounds manifest",
        "manifest missing proof_files",
        "missing required proof source file",
        "unmanifested proof source file",
        "unverified tactic ('sorry' or 'admit')",
        "checksum mismatch for file",
        "checksum mismatch for theorem",
        "the formal proof is incomplete",
    )
    if any(marker in joined for marker in manifest_markers):
        return cli_util.EXIT_MANIFEST_ERROR

    config_markers = (
        "no trusted public key is pinned",
        "ualbf_trusted_public_key",
        "default certificate",
        "expected exactly one --trace file",
        "no .json certificate files found",
        "malformed json in certificate",
        "certificate file not found",
    )
    if any(marker in joined for marker in config_markers):
        return cli_util.EXIT_CONFIG_ERROR

    return cli_util.EXIT_RUNTIME_IO_ERROR
