"""JSON result envelope, failure reporting, and typed exit-code classification for auditor."""

import sys
from collections.abc import Sequence

import cli_util

MANIFEST_FAILURE_CATEGORIES = frozenset(
    {
        "manifest_drift",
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


def _classify_audit_exit_code(failure_categories: dict[str, list[str]]) -> int:
    if any(cat in MANIFEST_FAILURE_CATEGORIES for cat in failure_categories):
        return cli_util.EXIT_MANIFEST_ERROR
    if any(cat in POLICY_FAILURE_CATEGORIES for cat in failure_categories):
        return cli_util.EXIT_CONFIG_ERROR
    return cli_util.EXIT_RUNTIME_IO_ERROR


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
    targeted_mode: bool = False,
    selected_theorems: Sequence[str] | None = None,
    selected_files: Sequence[str] | None = None,
) -> dict:
    payload: dict = {
        "status": "ok" if exit_code == cli_util.EXIT_SUCCESS else "error",
        "tool": "auditor",
        "check_mode": bool(check_mode),
        "exit_code": exit_code,
        "theorem_count": theorem_count,
        "verified_logic_hash": verified_logic_hash,
        "verified_extension_hash": verified_extension_hash,
        "failure_categories": {
            cat: list(details) for cat, details in failure_categories.items()
        },
    }
    if targeted_mode:
        payload["targeted_mode"] = True
        payload["selected_theorems"] = list(selected_theorems or [])
        payload["selected_files"] = list(selected_files or [])
    if message is not None:
        payload["message"] = message
    if hint is not None:
        payload["hint"] = hint
    return payload


def _report_manifest_failures(
    failure_categories,
    *,
    check_mode=False,
    manifest=None,
    json_mode=False,
    json_out=None,
    targeted_mode=False,
    selected_theorems=None,
    selected_files=None,
):
    category_messages = {
        "missing_lean": "Error: Manifest generation failed / tainted due to missing Lean compiler.",
        "lean_build": "Error: Lean build failed during 'lake build UALBF'.",
        "lean_timeout": "Error: Lean axiom extraction timed out after 30 seconds.",
        "lean_resolution": "Error: Lean theorem resolution failed for one or more CORE_THEOREMS.",
        "unapproved_axiom_or_sorry": "Error: Unproven placeholders ('sorry' or 'axiom') detected in CORE_THEOREMS.",
        "cross_language_bindings": "Error: Cross-language binding verification failed against semantic_verification_report.md.",
        "documentation": "Error: Documentation consistency checks failed.",
        "imports": "Error: Python import policy checks failed.",
        "manifest_drift": "Error: proof_manifest.json is out of sync with the current workspace. Run 'python3 auditor.py' to update it.",
    }
    for category, details in failure_categories.items():
        msg = category_messages.get(category, f"Error: Audit failed ({category}).")
        if details and category in ("lean_resolution", "unapproved_axiom_or_sorry"):
            preview = ", ".join(details[:5])
            if len(details) > 5:
                preview += f", ... (+{len(details) - 5} more)"
            print(f"{msg} [{preview}]", file=sys.stderr)
        else:
            print(msg, file=sys.stderr)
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
