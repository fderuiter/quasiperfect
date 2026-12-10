#!/usr/bin/env python3
"""UALBF Proof & Documentation Auditor CLI and backwards-compatible facade."""

import argparse
import os
import shutil  # noqa: F401
import subprocess
import sys
from collections.abc import Sequence
from typing import Any

import cli_util
from auditor_lib.bindings import (  # noqa: F401
    parse_semantic_verification_report,
    verify_cross_language_bindings,
)
from auditor_lib.docs import check_documentation  # noqa: F401
from auditor_lib.env import (  # noqa: F401
    ALLOWED_AXIOMS,
    CONJECTURAL_THEOREMS,
    CORE_THEOREMS,
    GHOST_PRUNING_BINDINGS,
    TOP_LEVEL_MANIFESTS,
    _atomic_copy_file,
    _compare_manifests,
    _emit_stage,
    _find_compiled_verification_lib,
    _find_root_file,
    check_lean_environment,
    ensure_verification_lib,
    fetch_proofwidgets_assets,
    get_repo_root,
    offline_lake_manifest,
    theorem_checksum,
    walk_dir,
)
from auditor_lib.imports import check_imports  # noqa: F401
from auditor_lib.json_output import (  # noqa: F401
    MANIFEST_FAILURE_CATEGORIES,
    POLICY_FAILURE_CATEGORIES,
    _build_audit_json_payload,
    _classify_audit_exit_code,
)
from auditor_lib.manifest import _generate_manifest_impl  # noqa: F401
from auditor_lib.staging import (  # noqa: F401
    _setup_staging_workspace,
    generate_manifest,
)

__version__ = "0.1.0"


def build_arg_parser() -> argparse.ArgumentParser:
    parser = cli_util.JSONAwareArgumentParser(
        description=(
            "Audit UALBF Lean 4 proofs, Verus specifications, and bounds manifests. "
            "By default, runs the full audit and regenerates proof_manifest.json in-place."
        ),
        epilog=cli_util.format_exit_codes_epilog(),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--check",
        action="store_true",
        default=False,
        help=(
            "Run the full audit in staging without modifying proof_manifest.json. "
            "Exits 1 in default text mode, or with typed exit codes in --json mode "
            "(2 for config/policy errors, 3 for manifest drift or verification failures, 1 for runtime/toolchain errors)."
        ),
    )
    parser.add_argument(
        "--json",
        action="store_true",
        default=False,
        help=(
            "Emit a machine-readable JSON audit result on stdout (keeping stage logs on stderr) "
            "and exit with typed exit codes."
        ),
    )
    parser.add_argument(
        "--theorem",
        action="append",
        default=[],
        metavar="NAME",
        help=(
            "Audit only the specified Lean theorem (exact fully qualified name or "
            "unambiguous short name from CORE_THEOREMS) in read-only mode without "
            "staging copies, TCB hashing, or modifying proof_manifest.json. Repeatable."
        ),
    )
    parser.add_argument(
        "--file",
        action="append",
        default=[],
        metavar="PATH",
        help=(
            "Audit only CORE_THEOREMS declared in the specified .lean file under "
            "lean4-proofs/ in read-only mode without staging copies, TCB hashing, "
            "or modifying proof_manifest.json. Repeatable."
        ),
    )
    parser.add_argument(
        "--repo-root",
        default=None,
        help="Optional workspace root directory (defaults to current directory or script directory).",
    )
    parser.add_argument(
        "--version",
        action="version",
        version=f"%(prog)s {__version__}",
    )
    return parser


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    return build_arg_parser().parse_args(argv)


def _format_cli_command(cmd: object) -> str:
    if isinstance(cmd, (list, tuple)):
        return " ".join(str(part) for part in cmd)
    return str(cmd)


def _run_audit_cli(
    argv: Sequence[str] | None = None,
    parsed_args: argparse.Namespace | None = None,
) -> int:
    args = parsed_args if parsed_args is not None else parse_args(argv)
    script_dir = os.path.dirname(os.path.abspath(__file__))
    effective_repo_root = args.repo_root
    if (
        effective_repo_root is None
        and not (
            os.path.exists("proof_manifest.json")
            or os.path.exists("bounds_manifest.json")
            or os.path.exists("lean4-proofs")
        )
        and os.path.exists(os.path.join(script_dir, "proof_manifest.json"))
    ):
        effective_repo_root = script_dir
    is_targeted = bool(args.theorem or args.file)
    cli_exc: cli_util.CLIInputError | None = None
    try:
        if args.repo_root is not None and not os.path.isdir(args.repo_root):
            raise cli_util.CLIInputError(
                f"ERROR: --repo-root directory does not exist: '{args.repo_root}'.",
                hint="Pass an existing workspace root directory to --repo-root.",
                error_code="config_error",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        if is_targeted and args.check:
            raise cli_util.CLIInputError(
                "ERROR: '--check' cannot be combined with '--theorem' or '--file'.",
                hint=(
                    "Targeted audit mode is always read-only and never modifies proof_manifest.json; "
                    "omit '--check' for targeted runs or omit filters for full manifest drift checks."
                ),
                error_code="config_error",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        if is_targeted:
            if effective_repo_root is not None:
                generate_manifest(
                    check=args.check,
                    json_mode=args.json,
                    repo_root=effective_repo_root,
                    theorems=args.theorem,
                    files=args.file,
                )
            else:
                generate_manifest(
                    check=args.check,
                    json_mode=args.json,
                    theorems=args.theorem,
                    files=args.file,
                )
        elif effective_repo_root is not None:
            generate_manifest(
                check=args.check,
                json_mode=args.json,
                repo_root=effective_repo_root,
            )
        else:
            generate_manifest(check=args.check, json_mode=args.json)
    except cli_util.CLIInputError as exc:
        cli_exc = exc
    except subprocess.CalledProcessError as exc:
        cmd_str = _format_cli_command(exc.cmd)
        detail = f" ({exc.stderr.strip()})" if getattr(exc, "stderr", None) else ""
        hint = (
            "Ensure Rust/Cargo and native dependencies (e.g. libz3-dev, libgmp-dev, pkg-config) are installed, then retry."
            if "cargo" in cmd_str
            else "Inspect the failing toolchain command output above and verify your build environment."
        )
        cli_exc = cli_util.CLIInputError(
            f"ERROR: Toolchain command failed with exit code {exc.returncode}: {cmd_str}{detail}",
            hint=hint,
            error_code="toolchain_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
        cli_exc.__cause__ = exc
    except FileNotFoundError as exc:
        missing = exc.filename or str(exc)
        cli_exc = cli_util.CLIInputError(
            f"ERROR: Required file or executable not found: {missing}",
            hint="Verify required toolchain binaries (cargo, lake, lean) and workspace manifests exist in your environment.",
            error_code="toolchain_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
        cli_exc.__cause__ = exc
    except OSError as exc:
        cli_exc = cli_util.CLIInputError(
            f"ERROR: Filesystem or I/O error: {exc}",
            hint="Check file permissions and workspace paths, then retry.",
            error_code="io_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
        cli_exc.__cause__ = exc
    except RuntimeError as exc:
        cli_exc = cli_util.CLIInputError(
            f"ERROR: {exc}",
            hint="Ensure verification-lib and verification_cli build cleanly (e.g. 'make -C ualbf-project verification-lib') and retry.",
            error_code="toolchain_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
        cli_exc.__cause__ = exc
    except ValueError as exc:
        cli_exc = cli_util.CLIInputError(
            f"ERROR: {exc}",
            hint="Check environment variables (against env_manifest.json) and workspace manifest or report inputs.",
            error_code="config_error",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
        cli_exc.__cause__ = exc

    if cli_exc is not None:
        if args.json:
            payload = _build_audit_json_payload(
                check_mode=args.check,
                exit_code=cli_exc.exit_code,
                theorem_count=None,
                verified_logic_hash=None,
                verified_extension_hash=None,
                failure_categories={cli_exc.error_code: [cli_exc.message]},
                error_code=cli_exc.error_code,
                message=cli_exc.message,
                hint=cli_exc.hint,
                targeted_mode=is_targeted,
                selected_theorems=[] if is_targeted else None,
                selected_files=[] if is_targeted else None,
            )
            cli_util.emit_json_result(payload)
            return cli_exc.exit_code
        if is_targeted and cli_exc.exit_code == cli_util.EXIT_CONFIG_ERROR:
            print(str(cli_exc), file=sys.stderr)
            return cli_exc.exit_code
        raise cli_exc

    return 0


def _infer_auditor_json_context(
    argv: Sequence[str] | None,
) -> tuple[bool, bool]:
    tokens = sys.argv[1:] if argv is None else argv
    before_sep: list[str] = []
    for token in tokens:
        if token == "--":
            break
        before_sep.append(token)
    check_mode = "--check" in before_sep
    targeted_mode = any(
        tok == "--theorem"
        or tok.startswith("--theorem=")
        or tok == "--file"
        or tok.startswith("--file=")
        for tok in before_sep
    )
    return check_mode, targeted_mode


def main(argv: Sequence[str] | None = None) -> None:
    json_requested = cli_util.has_json_flag(argv)
    inferred_check, inferred_targeted = _infer_auditor_json_context(argv)
    state: dict[str, Any] = {
        "check_mode": inferred_check,
        "targeted_mode": inferred_targeted,
    }

    def _build_error_payload(
        *,
        exit_code: int,
        error_code: str,
        message: str,
        hint: str | None,
        diagnostics: list[str],
    ) -> dict[str, Any]:
        targeted = bool(state["targeted_mode"])
        return _build_audit_json_payload(
            check_mode=bool(state["check_mode"]),
            exit_code=exit_code,
            theorem_count=None,
            verified_logic_hash=None,
            verified_extension_hash=None,
            failure_categories={error_code: [message]},
            error_code=error_code,
            message=message,
            hint=hint,
            diagnostics=diagnostics,
            targeted_mode=targeted,
            selected_theorems=[] if targeted else None,
            selected_files=[] if targeted else None,
        )

    def _entry() -> int:
        args = parse_args(argv)
        state["check_mode"] = bool(args.check)
        state["targeted_mode"] = bool(args.theorem or args.file)
        return _run_audit_cli(argv, parsed_args=args)

    mode = (
        "targeted" if inferred_targeted else ("check" if inferred_check else "generate")
    )
    cli_util.run_cli(
        _entry,
        json_mode=json_requested,
        tool="auditor",
        mode=mode,
        error_payload_builder=_build_error_payload,
    )


if __name__ == "__main__":
    main()
