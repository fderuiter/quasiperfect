"""CLI argument parsing and verification orchestration for verify_cert.py."""

import argparse
import contextlib
import io
import json
import os
import sys
from typing import Any

import cert_util
import cli_util
from verifier_lib import resolve_verify_cert_attr
from verifier_lib.audit import (
    _check_rigor_profile,  # noqa: F401
    audit_verified_certificates,
)
from verifier_lib.certificate import (
    verify_certificate,
    verify_telemetry_paths,
)
from verifier_lib.cli_json import (
    _classify_verify_cert_exit_code,
    _extract_diagnostics,
)
from verifier_lib.manifest import build_verified_manifest_context
from verifier_lib.meta import (
    _aggregate_node_certs,
    discover_candidate_certificates,
    verify_meta_certificate,
)
from verifier_lib.proof_tree import (
    verify_proof_tree_bundle,
    verify_proof_tree_file,
)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = cli_util.JSONAwareArgumentParser(
        description="Verify UALBF Formal Exhaustion Certificate",
        epilog=cli_util.format_exit_codes_epilog(),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--version",
        action="version",
        version="%(prog)s 0.1.0",
    )
    parser.add_argument(
        "--cert",
        nargs="+",
        default=None,
        help="Path(s) to formal_certificate.json",
    )
    parser.add_argument(
        "--manifest", default="proof_manifest.json", help="Path to proof_manifest.json"
    )
    parser.add_argument(
        "--trace",
        nargs="+",
        default=["trace.jsonl"],
        help="Path(s) to trace.jsonl file(s) or a directory of *.jsonl traces",
    )
    parser.add_argument(
        "--allow-conditional-traces",
        action="store_true",
        help="Exploratory opt-in: allow 'conditional:' trace records with a warning (NOT an unconditional proof)",
    )
    parser.add_argument(
        "--sidecar",
        nargs="+",
        default=["overflow_sidecar.log"],
        help="Path(s) to overflow_sidecar.log file(s) or a directory of sidecar logs",
    )
    parser.add_argument(
        "--require-sidecar",
        action="store_true",
        default=False,
        help="Fail closed if any certificate or leaf lacks a sidecar log digest",
    )
    parser.add_argument(
        "--allow-truncated-bounds",
        action="store_true",
        default=False,
        help="Exploratory opt-in: allow non-zero sieve_limit or max_exponent (NOT an exhaustive lower bound)",
    )
    parser.add_argument(
        "--allow-missing-sources",
        action="store_true",
        help="Allow verification without local Lean 4 proof source files",
    )
    parser.add_argument(
        "--min-rigor",
        type=float,
        default=None,
        help="Minimum acceptable rigor level (e.g. 0.05 for 5%%)",
    )
    parser.add_argument(
        "--allow-logic-mismatch",
        action="store_true",
        help="Allow execution to proceed despite logic/manifest hash mismatch",
    )
    parser.add_argument(
        "--proof-tree",
        default=None,
        help="Path to a proof-tree certificate JSON to verify via the Lean 4 checker",
    )
    parser.add_argument(
        "--proof-tree-bundle",
        default=None,
        help="Path to a sharded proof-tree bundle directory or bundle_manifest.json to verify in parallel via the Lean 4 checker",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=None,
        help="Number of parallel Lean 4 shard verification workers for --proof-tree-bundle (default: host CPU count)",
    )
    parser.add_argument(
        "--checkpoint",
        default=None,
        help="Optional JSON checkpoint file for resumable --proof-tree-bundle verification",
    )
    parser.add_argument(
        "--proof-tree-timeout",
        type=float,
        default=None,
        help="Optional per-invocation timeout in seconds for Lean 4 proof-tree verification (default: 300s for --proof-tree, unlimited for --proof-tree-bundle)",
    )
    parser.add_argument(
        "--validator-bin",
        default=None,
        help="Optional path to the compiled Lean 4 validator executable",
    )
    parser.add_argument(
        "--recovery-output",
        default=None,
        help="Optional path for recovery_work_units.json when telemetry path continuity gaps are detected",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        default=False,
        help="Emit a machine-readable JSON result envelope on stdout and exit with typed exit codes",
    )
    return parser


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    return build_arg_parser().parse_args(argv)


def _resolve_cert_inputs(cert_arg: str | list[str] | None) -> list[str]:
    """Resolve --cert arguments or auto-discover a candidate certificate."""
    if cert_arg is not None:
        return cert_arg if isinstance(cert_arg, list) else [cert_arg]

    default_cert = "formal_certificate.json"
    if os.path.exists(default_cert):
        return [default_cert]

    discover_fn = resolve_verify_cert_attr(
        "discover_candidate_certificates", discover_candidate_certificates
    )
    candidates = discover_fn(".")
    if len(candidates) == 1:
        candidate = candidates[0]
        print(
            f"Notice: Default certificate '{default_cert}' not found. "
            f"Auto-discovered candidate certificate: '{candidate}'"
        )
        return [candidate]
    if len(candidates) > 1:
        print(
            f"ERROR: Default certificate '{default_cert}' not found.\n"
            f"Multiple candidate certificate files found in working directory:",
            file=sys.stderr,
        )
        for cand in candidates:
            print(f"  - {cand}", file=sys.stderr)
        print(
            "\nUsage: python3 verify_cert.py --cert <path_to_cert>",
            file=sys.stderr,
        )
        sys.exit(1)

    print(
        f"ERROR: Default certificate '{default_cert}' not found and no candidate certificate files exist in working directory.\n"
        "Usage: python3 verify_cert.py --cert <path_to_cert>\n"
        "For CLI details, run: python3 verify_cert.py --help",
        file=sys.stderr,
    )
    sys.exit(1)


def _verify_combined_proof_tree(
    args: argparse.Namespace,
    summary: dict[str, Any],
    *,
    embedded_proof_tree_path: str | None = None,
) -> None:
    """Run optional proof-tree or proof-tree-bundle verification for combined --cert runs."""
    cli_proof_tree = getattr(args, "proof_tree", None)
    cli_bundle = getattr(args, "proof_tree_bundle", None)
    timeout = getattr(args, "proof_tree_timeout", None)
    validator_bin = getattr(args, "validator_bin", None)
    workers = getattr(args, "workers", None)
    checkpoint = getattr(args, "checkpoint", None)

    if cli_proof_tree and cli_bundle:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree and --proof-tree-bundle are mutually exclusive.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if cli_bundle and embedded_proof_tree_path:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree-bundle cannot be combined with a certificate that embeds 'proof_tree_path'.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    if cli_bundle:
        verify_proof_tree_bundle_fn = resolve_verify_cert_attr(
            "verify_proof_tree_bundle", verify_proof_tree_bundle
        )
        summary["proof_tree_bundle_path"] = cli_bundle
        bundle_summary = verify_proof_tree_bundle_fn(
            cli_bundle,
            validator_bin=validator_bin,
            workers=workers,
            checkpoint_path=checkpoint,
            timeout=timeout,
        )
        if isinstance(bundle_summary, dict):
            summary["bundle"] = bundle_summary
        return

    proof_tree_path = cli_proof_tree or embedded_proof_tree_path
    if proof_tree_path:
        verify_proof_tree_fn = resolve_verify_cert_attr(
            "verify_proof_tree_file", verify_proof_tree_file
        )
        summary["proof_tree_path"] = proof_tree_path
        if timeout is not None:
            verify_proof_tree_fn(
                proof_tree_path,
                validator_bin=validator_bin,
                timeout=timeout,
            )
        else:
            verify_proof_tree_fn(proof_tree_path, validator_bin=validator_bin)


def _try_handle_single_meta_cert(
    cert_path: str,
    args: argparse.Namespace,
    allow_missing_sources: bool,
    allow_logic_mismatch: bool,
    run_state: dict[str, Any],
    min_rigor: float = 0.0,
) -> None:
    """If cert_path is a meta-certificate JSON, verify it and exit."""
    summary = run_state["summary"]
    try:
        content_json = cert_util.BoundedJSONLoader().load_file(cert_path)
    except cert_util.CertificateError as e:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to load certificate '{cert_path}': {e}"
        ) from e
    except FileNotFoundError as e:
        raise cli_util.CLIInputError(
            f"ERROR: Certificate file not found: '{cert_path}'."
        ) from e
    except json.JSONDecodeError as e:
        raise cli_util.CLIInputError(
            f"ERROR: Malformed JSON in certificate '{cert_path}' "
            f"(line {e.lineno}, column {e.colno}): {e.msg}"
        ) from e
    except (OSError, UnicodeDecodeError) as e:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to read certificate '{cert_path}': {e}"
        ) from e

    if not (isinstance(content_json, dict) and "node_certificates" in content_json):
        return

    run_state["mode"] = "meta_certificate"
    build_ctx_fn = resolve_verify_cert_attr(
        "build_verified_manifest_context", build_verified_manifest_context
    )
    verify_meta_fn = resolve_verify_cert_attr(
        "verify_meta_certificate", verify_meta_certificate
    )
    audit_fn = resolve_verify_cert_attr(
        "audit_verified_certificates", audit_verified_certificates
    )
    try:
        manifest_ctx = build_ctx_fn(
            args.manifest,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
        )
        verified_leaves = verify_meta_fn(
            content_json,
            args.manifest,
            current_depth=0,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
            manifest_ctx=manifest_ctx,
            allow_truncated_bounds=args.allow_truncated_bounds,
        )
        summary["verified_leaves"] = len(verified_leaves)
        audit_fn(
            verified_leaves,
            min_rigor=min_rigor,
            trace_paths=args.trace,
            sidecar_paths=args.sidecar,
            allow_conditional_traces=args.allow_conditional_traces,
            allow_truncated_bounds=args.allow_truncated_bounds,
            require_sidecar=args.require_sidecar,
            manifest_path=args.manifest,
            manifest_ctx=manifest_ctx,
            summary=summary,
            single_mode=False,
        )
        _verify_combined_proof_tree(
            args,
            summary,
            embedded_proof_tree_path=content_json.get("proof_tree_path"),
        )
        sys.exit(0)
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)


def _execute_verify_cli(args: argparse.Namespace, run_state: dict) -> None:
    summary = run_state["summary"]

    verify_proof_tree_fn = resolve_verify_cert_attr(
        "verify_proof_tree_file", verify_proof_tree_file
    )
    verify_proof_tree_bundle_fn = resolve_verify_cert_attr(
        "verify_proof_tree_bundle", verify_proof_tree_bundle
    )
    if args.proof_tree and args.proof_tree_bundle:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree and --proof-tree-bundle are mutually exclusive.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if args.proof_tree_bundle and args.cert is None:
        run_state["mode"] = "proof_tree_bundle"
        summary["proof_tree_bundle_path"] = args.proof_tree_bundle
        bundle_summary = verify_proof_tree_bundle_fn(
            args.proof_tree_bundle,
            validator_bin=args.validator_bin,
            workers=args.workers,
            checkpoint_path=args.checkpoint,
            timeout=args.proof_tree_timeout,
        )
        if isinstance(bundle_summary, dict):
            summary["bundle"] = bundle_summary
        sys.exit(0)
    if args.proof_tree and args.cert is None:
        run_state["mode"] = "proof_tree"
        summary["proof_tree_path"] = args.proof_tree
        if args.proof_tree_timeout is not None:
            verify_proof_tree_fn(
                args.proof_tree,
                validator_bin=args.validator_bin,
                timeout=args.proof_tree_timeout,
            )
        else:
            verify_proof_tree_fn(args.proof_tree, validator_bin=args.validator_bin)
        sys.exit(0)

    allow_logic_mismatch = args.allow_logic_mismatch or cli_util.get_env_var(
        "UALBF_ALLOW_LOGIC_MISMATCH", False
    )

    min_rigor = args.min_rigor
    if min_rigor is None:
        min_rigor = cli_util.get_env_var("UALBF_MIN_RIGOR", 0.0)

    allow_missing_sources = args.allow_missing_sources or cli_util.get_env_var(
        "UALBF_ALLOW_MISSING_SOURCES", False
    )

    summary["allow_logic_mismatch"] = bool(allow_logic_mismatch)
    summary["allow_missing_sources"] = bool(allow_missing_sources)
    summary["allow_truncated_bounds"] = bool(args.allow_truncated_bounds)
    summary["require_sidecar"] = bool(args.require_sidecar)
    summary["min_rigor"] = min_rigor

    certs = _resolve_cert_inputs(args.cert)
    summary["cert_paths"] = list(certs)

    if len(certs) == 1 and not os.path.isdir(certs[0]):
        _try_handle_single_meta_cert(
            certs[0],
            args,
            allow_missing_sources,
            allow_logic_mismatch,
            run_state,
            min_rigor=min_rigor,
        )

    cert_files = []
    for c in certs:
        if os.path.isdir(c):
            dir_certs = [
                os.path.join(c, f) for f in sorted(os.listdir(c)) if f.endswith(".json")
            ]
            if not dir_certs:
                raise cli_util.CLIInputError(
                    f"ERROR: No .json certificate files found in directory '{c}'.",
                    hint="Provide a directory containing one or more *.json certificate files or pass a certificate file path directly.",
                )
            cert_files.extend(dir_certs)
        else:
            cert_files.append(c)

    if not cert_files:
        raise cli_util.CLIInputError(
            "ERROR: No .json certificate files found to verify."
        )

    summary["cert_paths"] = list(cert_files)

    if len(cert_files) > 1:
        _aggregate_node_certs(
            cert_files,
            args,
            allow_missing_sources,
            allow_logic_mismatch,
            run_state,
            min_rigor=min_rigor,
        )
        _verify_combined_proof_tree(args, summary)
        sys.exit(0)

    run_state["mode"] = "single_certificate"
    build_ctx_fn = resolve_verify_cert_attr(
        "build_verified_manifest_context", build_verified_manifest_context
    )
    verify_cert_fn = resolve_verify_cert_attr("verify_certificate", verify_certificate)
    verify_paths_fn = resolve_verify_cert_attr(
        "verify_telemetry_paths", verify_telemetry_paths
    )
    audit_fn = resolve_verify_cert_attr(
        "audit_verified_certificates", audit_verified_certificates
    )

    manifest_ctx = build_ctx_fn(
        args.manifest,
        allow_missing_sources=allow_missing_sources,
        allow_logic_mismatch=allow_logic_mismatch,
    )
    cert = verify_cert_fn(
        cert_files[0],
        args.manifest,
        allow_missing_sources=allow_missing_sources,
        allow_logic_mismatch=allow_logic_mismatch,
        manifest_ctx=manifest_ctx,
        allow_truncated_bounds=args.allow_truncated_bounds,
    )
    if getattr(args, "recovery_output", None) is not None:
        verify_paths_fn([cert], recovery_output_path=args.recovery_output)
    else:
        verify_paths_fn([cert])
    tel = cert.get("telemetry", {})
    summary["target_min_log10"] = tel.get("target_min_log10")
    summary["target_max_log10"] = tel.get("target_max_log10")

    audit_fn(
        [cert],
        min_rigor=min_rigor,
        trace_paths=args.trace,
        sidecar_paths=args.sidecar,
        allow_conditional_traces=args.allow_conditional_traces,
        allow_truncated_bounds=args.allow_truncated_bounds,
        require_sidecar=args.require_sidecar,
        manifest_path=args.manifest,
        manifest_ctx=manifest_ctx,
        summary=summary,
        single_mode=True,
    )

    _verify_combined_proof_tree(
        args,
        summary,
        embedded_proof_tree_path=cert.get("proof_tree_path"),
    )


def main(argv: list[str] | None = None) -> None:
    json_requested = cli_util.has_json_flag(argv)
    try:
        args = parse_args(argv)
    except cli_util.CLIInputError as exc:
        if json_requested:
            payload = cli_util.build_json_envelope(
                tool="verify_cert",
                mode="default",
                exit_code=exc.exit_code,
                summary={},
                diagnostics=[exc.message],
                error_code=exc.error_code,
                message=exc.message,
                hint=exc.hint,
            )
            cli_util.emit_json_result(payload)
            sys.exit(exc.exit_code)
        raise
    if args.proof_tree_bundle and args.cert is None:
        initial_mode = "proof_tree_bundle"
        initial_summary: dict = {
            "proof_tree_bundle_path": args.proof_tree_bundle,
        }
    elif args.proof_tree and args.cert is None:
        initial_mode = "proof_tree"
        initial_summary = {
            "proof_tree_path": args.proof_tree,
        }
    else:
        initial_mode = "single_certificate"
        sidecar_list = (
            list(args.sidecar) if isinstance(args.sidecar, list) else [args.sidecar]
        )
        initial_summary = {
            "manifest_path": args.manifest,
            "trace_paths": (
                list(args.trace) if isinstance(args.trace, list) else [args.trace]
            ),
            "sidecar_path": (
                sidecar_list[0] if len(sidecar_list) == 1 else list(sidecar_list)
            ),
            "sidecar_paths": list(sidecar_list),
            "proof_tree_path": args.proof_tree,
            "proof_tree_bundle_path": args.proof_tree_bundle,
        }

    run_state: dict = {
        "mode": initial_mode,
        "summary": initial_summary,
    }

    if not args.json:
        _execute_verify_cli(args, run_state)
        return

    json_out = sys.stdout
    stdout_buf = io.StringIO()
    stderr_buf = io.StringIO()
    exit_code = cli_util.EXIT_SUCCESS
    caught_exc: BaseException | None = None

    with contextlib.redirect_stdout(stdout_buf), contextlib.redirect_stderr(stderr_buf):
        try:
            _execute_verify_cli(args, run_state)
        except SystemExit as exc:
            if exc.code in (None, 0):
                exit_code = cli_util.EXIT_SUCCESS
            else:
                caught_exc = exc
                diagnostics = _extract_diagnostics(
                    stdout_buf.getvalue(), stderr_buf.getvalue()
                )
                exit_code = _classify_verify_cert_exit_code(diagnostics)
        except cli_util.CLIInputError as exc:
            caught_exc = exc
            diagnostics = _extract_diagnostics(
                stdout_buf.getvalue(), stderr_buf.getvalue(), exc
            )
            exit_code = _classify_verify_cert_exit_code(diagnostics, exc)
        except OSError as exc:
            caught_exc = cli_util.CLIInputError(
                f"ERROR: Filesystem or I/O error: {exc}",
                hint="Check file permissions and paths, then retry.",
                error_code="io_error",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )
            exit_code = cli_util.EXIT_RUNTIME_IO_ERROR
        except Exception as exc:
            caught_exc = cli_util.CLIInputError(
                f"ERROR: Unexpected {type(exc).__name__}: {exc}",
                hint="Re-run without --json to inspect full diagnostic output if needed.",
                error_code="runtime_error",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )
            exit_code = cli_util.EXIT_RUNTIME_IO_ERROR

    diagnostics = _extract_diagnostics(
        stdout_buf.getvalue(), stderr_buf.getvalue(), caught_exc
    )
    error_code: str | None = None
    message: str | None = None
    hint: str | None = None
    if exit_code != cli_util.EXIT_SUCCESS:
        if isinstance(caught_exc, cli_util.CLIInputError):
            error_code = caught_exc.error_code
            message = caught_exc.message
            hint = caught_exc.hint
        else:
            error_code = cli_util.default_error_code_for_exit_code(exit_code)
            non_warning = [
                d
                for d in diagnostics
                if not d.lower().startswith("warning:")
                and not d.lower().startswith("hint:")
            ]
            message = (
                non_warning[0]
                if non_warning
                else (diagnostics[0] if diagnostics else None)
            )
            hint_lines = [d for d in diagnostics if d.lower().startswith("hint:")]
            if hint_lines:
                hint = hint_lines[0].split(":", 1)[1].strip() or None

    payload = cli_util.build_json_envelope(
        tool="verify_cert",
        mode=run_state["mode"],
        exit_code=exit_code,
        summary=run_state["summary"],
        diagnostics=diagnostics,
        error_code=error_code,
        message=message,
        hint=hint,
    )
    cli_util.emit_json_result(payload, stream=json_out)
    if exit_code != cli_util.EXIT_SUCCESS:
        sys.exit(exit_code)
