"""CLI argument parsing and entrypoint for reference_search.py."""

from __future__ import annotations

import argparse
import json
import sys

import cli_util
import verify_cert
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
    parser = argparse.ArgumentParser(
        description=(
            "Pure-Python exact reference search for quasiperfect numbers with "
            "Lean 4 proof-tree certificate emission."
        )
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
            "Verify the emitted proof tree via verify_cert.py --proof-tree "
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
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = resolve_reference_search_attr("build_arg_parser", build_arg_parser)()
    args = parser.parse_args(argv)

    if args.verify:
        if args.mode != "proof-tree":
            print(
                "ERROR: --verify is only supported with --mode proof-tree.",
                file=sys.stderr,
            )
            return cli_util.EXIT_CONFIG_ERROR
        if not args.output:
            print(
                "ERROR: --verify requires --output to write the proof-tree certificate before verification.",
                file=sys.stderr,
            )
            return cli_util.EXIT_CONFIG_ERROR

    parse_bound_fn = resolve_reference_search_attr("parse_bound", parse_bound)
    try:
        bound = parse_bound_fn(args.bound)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return cli_util.EXIT_CONFIG_ERROR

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
    verify_cert_mod = resolve_reference_search_attr("verify_cert", verify_cert)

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
            print(json.dumps(payload, indent=2, sort_keys=True))
            return 0

        cert = emit_tree_fn(
            bound,
            bipartition_threshold=args.bipartition_threshold,
            max_factor_steps=args.max_factor_steps,
            max_nodes=args.max_nodes,
        )
        if args.output:
            out_path = write_tree_fn(cert, args.output)
            print(f"Wrote proof-tree certificate for N <= {bound} to {out_path}")
            if args.verify:
                verify_cert_mod.verify_proof_tree_file(str(out_path))
        else:
            sys.stdout.write(f'{{"bound":{json.dumps(str(bound))},"tree":')
            write_iter_fn(cert["tree"], sys.stdout)
            sys.stdout.write("}\n")
        return 0
    except cli_util.CLIInputError as exc:
        print(str(exc), file=sys.stderr)
        return cli_util.EXIT_RUNTIME_IO_ERROR
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return cli_util.EXIT_CONFIG_ERROR
    except ReferenceSearchError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return cli_util.EXIT_RUNTIME_IO_ERROR
