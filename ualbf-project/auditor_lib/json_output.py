"""JSON result envelope, failure reporting, and typed exit-code classification for auditor."""

import sys
from collections.abc import Sequence
from typing import Any, TextIO

import cli_util
from auditor_lib.manifest_lean import LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS

MANIFEST_FAILURE_CATEGORIES = frozenset(
    {
        "manifest_drift",
        "manifest_error",
        "cross_language_bindings",
        "unapproved_axiom_or_sorry",
        "unmanifested_proof_file",
    }
)
POLICY_FAILURE_CATEGORIES = frozenset(
    {
        "documentation",
        "imports",
        "config_error",
        "input_error",
    }
)

CATEGORY_MESSAGES = {
    "missing_lean": "Error: Manifest generation failed / tainted due to missing Lean compiler.",
    "lean_build": "Error: Lean build failed during 'lake build UALBF'.",
    "lean_timeout": (
        f"Error: Lean axiom extraction timed out after {LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS} seconds."
    ),
    "lean_resolution": "Error: Lean theorem resolution failed for one or more CORE_THEOREMS.",
    "unapproved_axiom_or_sorry": "Error: Unproven placeholders ('sorry' or 'axiom') detected in CORE_THEOREMS.",
    "cross_language_bindings": "Error: Cross-language binding verification failed against semantic_verification_report.md.",
    "documentation": "Error: Documentation consistency checks failed.",
    "imports": "Error: Python import policy checks failed.",
    "manifest_drift": "Error: proof_manifest.json is out of sync with the current workspace. Run 'python3 auditor.py' to update it.",
    "unmanifested_proof_file": "Error: Unmanifested proof source file(s) found on disk.",
}


def _classify_audit_exit_code(failure_categories: dict[str, list[str]]) -> int:
    if any(cat in MANIFEST_FAILURE_CATEGORIES for cat in failure_categories):
        return cli_util.EXIT_MANIFEST_ERROR
    if any(cat in POLICY_FAILURE_CATEGORIES for cat in failure_categories):
        return cli_util.EXIT_CONFIG_ERROR
    return cli_util.EXIT_RUNTIME_IO_ERROR


def _select_audit_error_code(
    failure_categories: dict[str, list[str]],
    exit_code: int,
) -> str:
    for cat in failure_categories:
        if cat in MANIFEST_FAILURE_CATEGORIES:
            return cat
    for cat in failure_categories:
        if cat in POLICY_FAILURE_CATEGORIES:
            return cat
    if failure_categories:
        return next(iter(failure_categories))
    return cli_util.default_error_code_for_exit_code(exit_code)


def _format_category_diagnostic(category: str, details: list[str]) -> str:
    msg = CATEGORY_MESSAGES.get(category, f"Error: Audit failed ({category}).")
    if details and category in ("lean_resolution", "unapproved_axiom_or_sorry"):
        preview = ", ".join(details[:5])
        if len(details) > 5:
            preview += f", ... (+{len(details) - 5} more)"
        return f"{msg} [{preview}]"
    return msg


def _collect_audit_diagnostics(
    failure_categories: dict[str, list[str]],
    message: str | None = None,
) -> list[str]:
    diagnostics: list[str] = []
    seen: set[str] = set()

    def _add(item: str) -> None:
        cleaned = item.strip()
        if cleaned and cleaned not in seen:
            seen.add(cleaned)
            diagnostics.append(cleaned)

    if message:
        _add(message)

    for category, details in failure_categories.items():
        if category in CATEGORY_MESSAGES:
            _add(_format_category_diagnostic(category, details))
            if details and category not in (
                "lean_resolution",
                "unapproved_axiom_or_sorry",
            ):
                for detail in details:
                    _add(detail)
        elif details:
            for detail in details:
                _add(detail)
        else:
            _add(f"Error: Audit failed ({category}).")

    return diagnostics


def _build_audit_json_payload(
    *,
    check_mode: bool,
    exit_code: int,
    theorem_count: int | None,
    verified_logic_hash: str | None,
    verified_extension_hash: str | None,
    failure_categories: dict[str, list[str]],
    message: str | None = None,
    hint: str | None = None,
    error_code: str | None = None,
    diagnostics: list[str] | None = None,
    targeted_mode: bool = False,
    selected_theorems: Sequence[str] | None = None,
    selected_files: Sequence[str] | None = None,
) -> dict:
    normalized_failures = {
        cat: list(details) for cat, details in failure_categories.items()
    }
    legacy_fields: dict[str, Any] = {
        "check_mode": bool(check_mode),
        "theorem_count": theorem_count,
        "verified_logic_hash": verified_logic_hash,
        "verified_extension_hash": verified_extension_hash,
        "failure_categories": normalized_failures,
    }
    if targeted_mode:
        legacy_fields["targeted_mode"] = True
        legacy_fields["selected_theorems"] = list(selected_theorems or [])
        legacy_fields["selected_files"] = list(selected_files or [])
    resolved_diagnostics = (
        list(diagnostics)
        if diagnostics is not None
        else _collect_audit_diagnostics(normalized_failures, message=message)
    )
    resolved_error_code = error_code
    if exit_code != cli_util.EXIT_SUCCESS and resolved_error_code is None:
        resolved_error_code = _select_audit_error_code(normalized_failures, exit_code)

    mode = "targeted" if targeted_mode else ("check" if check_mode else "generate")

    return cli_util.build_json_envelope(
        tool="auditor",
        mode=mode,
        exit_code=exit_code,
        summary=legacy_fields,
        diagnostics=resolved_diagnostics,
        error_code=resolved_error_code,
        message=message,
        hint=hint,
        extra=legacy_fields,
    )


def _report_manifest_failures(
    failure_categories: dict[str, list[str]],
    *,
    check_mode: bool = False,
    manifest: dict[str, Any] | None = None,
    json_mode: bool = False,
    json_out: TextIO | None = None,
    targeted_mode: bool = False,
    selected_theorems: Sequence[str] | None = None,
    selected_files: Sequence[str] | None = None,
) -> None:
    for category, details in failure_categories.items():
        print(_format_category_diagnostic(category, details), file=sys.stderr)
    if json_mode:
        exit_code = _classify_audit_exit_code(failure_categories)
        manifest_dict = manifest or {}
        theorem_count = (
            len(selected_theorems)
            if targeted_mode and selected_theorems is not None
            else len(manifest_dict.get("theorems", []))
        )
        payload = _build_audit_json_payload(
            check_mode=check_mode,
            exit_code=exit_code,
            theorem_count=theorem_count,
            verified_logic_hash=manifest_dict.get("verified_logic_hash"),
            verified_extension_hash=manifest_dict.get("verified_extension_hash"),
            failure_categories=failure_categories,
            targeted_mode=targeted_mode,
            selected_theorems=selected_theorems,
            selected_files=selected_files,
        )
        cli_util.emit_json_result(payload, stream=json_out)
        sys.exit(exit_code)
    sys.exit(1)
