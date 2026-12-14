"""CLI argument parsing and entrypoint for reference_search.py."""

from __future__ import annotations

import argparse
import json
import sys
from typing import Any

import cli_util
from reference_search_lib import resolve_reference_search_attr
from reference_search_lib.dfs import run_reference_search
from reference_search_lib.factorization import (
    DEFAULT_MAX_FACTOR_STEPS,
    ReferenceSearchError,
)
from reference_search_lib.proof_tree import (
    DEFAULT_BIPARTITION_THRESHOLD,
    _write_tree_json_iterative,
    emit_proof_tree,
    write_proof_tree_json,
)


def parse_bound(raw: str) -> int:
    """Parse an exact positive integer bound such as `'1000000'`, `'1_000_000'`, or `'10^6'`."""
    cleaned = raw.strip().replace("_", "")
    if "^" in cleaned:
        parts = cleaned.split("^")
        if len(parts) != 2 or not parts[0].isdigit() or not parts[1].isdigit():
            raise ValueError(f"Invalid exponential bound syntax: {raw!r}")
        base = int(parts[0])
        exp = int(parts[1])
        value = base**exp
    else:
        if not cleaned.isdigit():
            raise ValueError(f"Bound must be a positive integer, got {raw!r}")
        value = int(cleaned)
    if value < 1:
        raise ValueError(f"Bound must be >= 1, got {value}")
    return value


def build_arg_parser() -> argparse.ArgumentParser:
    parser = cli_util.JSONAwareArgumentParser(
        description=(
            "Pure-Python exact reference search for quasiperfect numbers with "
            "Lean 4 proof-tree certificate emission."
        ),
        epilog=cli_util.format_exit_codes_epilog(),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--version",
        action="version",
        version="%(prog)s 0.1.0",
    )
    parser.add_argument(
        "--bound",
        required=True,
        help="Upper bound B for N <= B (e.g. 1000000 or 10^6).",
    )
    parser.add_argument(
        "--mode",
        choices=("proof-tree", "search"),
        default="proof-tree",
        help=(
            "'proof-tree' emits a Lean-4-verifiable JSON certificate; "
            "'search' runs the abundancy/discriminant reference search and prints telemetry."
        ),
    )
    parser.add_argument(
        "--output",
        help="Destination path for the emitted JSON proof-tree certificate.",
    )
    parser.add_argument(
        "--verify",
        action="store_true",
        help=(
            "Verify the emitted proof tree using the local Python mirror verifier "
            "(requires --mode proof-tree and --output)."
        ),
    )
    parser.add_argument(
        "--bipartition-threshold",
        type=int,
        default=DEFAULT_BIPARTITION_THRESHOLD,
        help=f"z_max threshold for switching to split_bipartition (default: {DEFAULT_BIPARTITION_THRESHOLD}).",
    )
    parser.add_argument(
        "--max-factor-steps",
        type=int,
        default=DEFAULT_MAX_FACTOR_STEPS,
        help=f"Maximum factorization steps per sigma(p^(2e)) call (default: {DEFAULT_MAX_FACTOR_STEPS}).",
    )
    parser.add_argument(
        "--max-nodes",
        type=int,
        default=None,
        help="Optional node visit budget (aborts with non-zero exit if exceeded).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        default=False,
        help="Emit a machine-readable JSON result envelope on stdout and exit with typed exit codes.",
    )
    return parser


def _emit_error(
    message: str,
    *,
    exit_code: int,
    mode: str,
    json_mode: bool,
    error_code: str | None = None,
    hint: str | None = None,
    summary: dict[str, Any] | None = None,
) -> int:
    if json_mode:
        payload = cli_util.build_json_envelope(
            tool="reference_search",
            mode=mode,
            exit_code=exit_code,
            summary=summary or {},
            diagnostics=[message],
            error_code=error_code,
            message=message,
            hint=hint,
        )
        cli_util.emit_json_result(payload)
        return exit_code
    full_message = f"{message}\nHint: {hint}" if hint else message
    print(full_message, file=sys.stderr)
    return exit_code


def main(argv: list[str] | None = None) -> int:
    json_requested = cli_util.has_json_flag(argv)
    parser = resolve_reference_search_attr("build_arg_parser", build_arg_parser)()
    try:
        args = parser.parse_args(argv)
    except cli_util.CLIInputError as exc:
        return _emit_error(
            exc.message,
            exit_code=exc.exit_code,
            mode="default",
            json_mode=json_requested,
            error_code=exc.error_code,
            hint=exc.hint,
        )

    json_mode = bool(getattr(args, "json", False))

    if args.verify:
        if args.mode != "proof-tree":
            return _emit_error(
                "ERROR: --verify is only supported with --mode proof-tree.",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
                mode=args.mode,
                json_mode=json_mode,
                error_code="config_error",
            )
        if not args.output:
            return _emit_error(
                "ERROR: --verify requires --output to write the proof-tree certificate before verification.",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
                mode=args.mode,
                json_mode=json_mode,
                error_code="config_error",
            )

    if args.mode == "search" and args.output:
        return _emit_error(
            "ERROR: --output is only supported with --mode proof-tree.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
            mode=args.mode,
            json_mode=json_mode,
            error_code="config_error",
        )

    parse_bound_fn = resolve_reference_search_attr("parse_bound", parse_bound)
    try:
        bound = parse_bound_fn(args.bound)
    except ValueError as exc:
        return _emit_error(
            f"ERROR: {exc}",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
            mode=args.mode,
            json_mode=json_mode,
            error_code="config_error",
        )

    run_search_fn = resolve_reference_search_attr(
        "run_reference_search", run_reference_search
    )
    emit_tree_fn = resolve_reference_search_attr("emit_proof_tree", emit_proof_tree)
    write_tree_fn = resolve_reference_search_attr(
        "write_proof_tree_json", write_proof_tree_json
    )
    write_iter_fn = resolve_reference_search_attr(
        "_write_tree_json_iterative", _write_tree_json_iterative
    )
    from reference_search_lib.verifier import verify_tree_locally

    verify_local_fn = resolve_reference_search_attr(
        "verify_tree_locally", verify_tree_locally
    )

    try:
        if args.mode == "search":
            summary = run_search_fn(
                bound,
                max_factor_steps=args.max_factor_steps,
                max_nodes=args.max_nodes,
            )
            payload = {
                "bound": str(summary.bound),
                "nodes_visited": summary.nodes_visited,
                "candidates_found": summary.candidates_found,
                "pruned_by_rule": summary.pruned_by_rule,
            }
            if json_mode:
                cli_util.emit_json_result(
                    cli_util.build_json_envelope(
                        tool="reference_search",
                        mode="search",
                        exit_code=cli_util.EXIT_SUCCESS,
                        summary=payload,
                    )
                )
            else:
                print(json.dumps(payload, indent=2, sort_keys=True))
            return cli_util.EXIT_SUCCESS

        cert = emit_tree_fn(
            bound,
            bipartition_threshold=args.bipartition_threshold,
            max_factor_steps=args.max_factor_steps,
            max_nodes=args.max_nodes,
        )
        if args.output:
            out_path = write_tree_fn(cert, args.output)
            if json_mode:
                if args.verify:
                    ok, msg = verify_local_fn(cert)
                    if not ok:
                        raise ReferenceSearchError(
                            f"Proof tree verification failed: {msg}"
                        )
                cli_util.emit_json_result(
                    cli_util.build_json_envelope(
                        tool="reference_search",
                        mode="proof-tree",
                        exit_code=cli_util.EXIT_SUCCESS,
                        summary={
                            "bound": str(bound),
                            "output_path": str(out_path),
                            "verified": bool(args.verify),
                        },
                    )
                )
            else:
                print(f"Wrote proof-tree certificate for N <= {bound} to {out_path}")
                if args.verify:
                    ok, msg = verify_local_fn(cert)
                    if not ok:
                        raise ReferenceSearchError(
                            f"Proof tree verification failed: {msg}"
                        )
                    print(msg)
        elif json_mode:
            cli_util.emit_json_result(
                cli_util.build_json_envelope(
                    tool="reference_search",
                    mode="proof-tree",
                    exit_code=cli_util.EXIT_SUCCESS,
                    summary={"bound": str(bound), "verified": False},
                    extra={"certificate": cert},
                )
            )
        else:
            sys.stdout.write(f'{{"bound":{json.dumps(str(bound))},"tree":')
            write_iter_fn(cert["tree"], sys.stdout)
            sys.stdout.write("}\n")
        return cli_util.EXIT_SUCCESS
    except cli_util.CLIInputError as exc:
        return _emit_error(
            exc.message,
            exit_code=exc.exit_code,
            mode=args.mode,
            json_mode=json_mode,
            error_code=exc.error_code,
            hint=exc.hint,
        )
    except OSError as exc:
        return _emit_error(
            f"ERROR: Filesystem or I/O error: {exc}",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            mode=args.mode,
            json_mode=json_mode,
            error_code="io_error",
            hint="Check the destination path and permissions, then retry.",
        )
    except ValueError as exc:
        return _emit_error(
            f"ERROR: {exc}",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
            mode=args.mode,
            json_mode=json_mode,
            error_code="config_error",
        )
    except ReferenceSearchError as exc:
        return _emit_error(
            f"ERROR: {exc}",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            mode=args.mode,
            json_mode=json_mode,
            error_code="runtime_error",
        )
