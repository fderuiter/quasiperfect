"""CLI argument parsing and verification orchestration for verify_cert.py."""

import argparse
import json
import os
import sys

import cert_util
import cli_util
from verifier_lib import resolve_verify_cert_attr
from verifier_lib.certificate import (
    check_continuity,
    verify_certificate,
    verify_telemetry_paths,
)
from verifier_lib.manifest import build_verified_manifest_context
from verifier_lib.meta import (
    discover_candidate_certificates,
    verify_meta_certificate,
)
from verifier_lib.proof_tree import verify_proof_tree_file
from verifier_lib.trace import (
    verify_meta_certificate_traces,
    verify_sidecar_file,
    verify_trace_file,
)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Verify UALBF Formal Exhaustion Certificate"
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
        "--sidecar", default="overflow_sidecar.log", help="Path to overflow_sidecar.log"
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
        "--validator-bin",
        default=None,
        help="Optional path to the compiled Lean 4 validator executable",
    )
    return parser


def _resolve_cert_inputs(cert_arg):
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


def _try_handle_single_meta_cert(
    cert_path, args, allow_missing_sources, allow_logic_mismatch
):
    """If cert_path is a meta-certificate JSON, verify it and exit."""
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

    verify_meta_fn = resolve_verify_cert_attr(
        "verify_meta_certificate", verify_meta_certificate
    )
    verify_meta_traces_fn = resolve_verify_cert_attr(
        "verify_meta_certificate_traces", verify_meta_certificate_traces
    )
    verify_proof_tree_fn = resolve_verify_cert_attr(
        "verify_proof_tree_file", verify_proof_tree_file
    )
    try:
        verified_leaves = verify_meta_fn(
            content_json,
            args.manifest,
            current_depth=0,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
        )
        verify_meta_traces_fn(
            verified_leaves,
            args.trace,
            allow_conditional_traces=args.allow_conditional_traces,
        )
        proof_tree_path = args.proof_tree or content_json.get("proof_tree_path")
        if proof_tree_path:
            verify_proof_tree_fn(proof_tree_path, validator_bin=args.validator_bin)
        sys.exit(0)
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)


def _aggregate_node_certs(
    cert_files, args, allow_missing_sources, allow_logic_mismatch
):
    """Verify multiple node certificates, check continuity, and emit meta_certificate.json."""
    print(f"\n--- Aggregating and Verifying {len(cert_files)} Node Certificates ---")
    build_ctx_fn = resolve_verify_cert_attr(
        "build_verified_manifest_context", build_verified_manifest_context
    )
    verify_cert_fn = resolve_verify_cert_attr("verify_certificate", verify_certificate)
    check_cont_fn = resolve_verify_cert_attr("check_continuity", check_continuity)
    verify_paths_fn = resolve_verify_cert_attr(
        "verify_telemetry_paths", verify_telemetry_paths
    )
    verify_proof_tree_fn = resolve_verify_cert_attr(
        "verify_proof_tree_file", verify_proof_tree_file
    )

    manifest_ctx = build_ctx_fn(
        args.manifest,
        allow_missing_sources=allow_missing_sources,
        allow_logic_mismatch=allow_logic_mismatch,
    )
    loaded_certs = [
        verify_cert_fn(
            cf,
            args.manifest,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
            manifest_ctx=manifest_ctx,
        )
        for cf in cert_files
    ]

    check_cont_fn(loaded_certs)
    verify_paths_fn(loaded_certs)

    agg_tel = loaded_certs[0]["telemetry"].copy()
    all_path_ranges: list = []
    for c in loaded_certs:
        path_ranges = (
            c["telemetry"].get("path_ranges") or c["telemetry"].get("inner_paths") or []
        )
        all_path_ranges.extend(path_ranges)
    if all_path_ranges:
        agg_tel["path_ranges"] = all_path_ranges

    agg_tel["target_min_log10"] = loaded_certs[0]["telemetry"]["target_min_log10"]
    agg_tel["target_max_log10"] = loaded_certs[-1]["telemetry"]["target_max_log10"]
    agg_tel["total_branches_searched"] = sum(
        c["telemetry"]["total_branches_searched"] for c in loaded_certs
    )
    agg_tel["abundance_pruned"] = sum(
        c["telemetry"]["abundance_pruned"] for c in loaded_certs
    )
    agg_tel["raycast_pruned"] = sum(
        c["telemetry"]["raycast_pruned"] for c in loaded_certs
    )
    agg_tel["phase2_execution_time_ms"] = sum(
        c["telemetry"]["phase2_execution_time_ms"] for c in loaded_certs
    )
    agg_tel["total_execution_time_ms"] = sum(
        c["telemetry"]["total_execution_time_ms"] for c in loaded_certs
    )
    agg_tel["math_interruptions"] = sum(
        c["telemetry"]["math_interruptions"] for c in loaded_certs
    )
    if agg_tel["math_interruptions"] > 0:
        print(
            f"ERROR: Aggregated certificate set contains {agg_tel['math_interruptions']} math interruption(s). Rejecting master certificate aggregation.",
            file=sys.stderr,
        )
        sys.exit(1)
    assert (
        agg_tel["math_interruptions"] == 0
    ), f"Aggregated math_interruptions must be 0, got {agg_tel['math_interruptions']}"
    agg_tel["bounds_exceeded"] = any(
        c["telemetry"].get("bounds_exceeded", False) for c in loaded_certs
    )
    if agg_tel["bounds_exceeded"]:
        print(
            "ERROR: Aggregated certificate set contains bounds_exceeded == true. Rejecting master certificate aggregation.",
            file=sys.stderr,
        )
        sys.exit(1)

    agg_sigs = [c["signature"] for c in loaded_certs]
    any_conditional = any(c.get("is_conditional", False) for c in loaded_certs)
    conjecture_info = None
    for c in loaded_certs:
        if c.get("conjecture"):
            conjecture_info = c.get("conjecture")
            break

    all_comp_witnesses = []
    for c in loaded_certs:
        if c.get("compositeness_witnesses"):
            all_comp_witnesses.extend(c["compositeness_witnesses"])

    master_cert = {
        "meta_manifest_hash": loaded_certs[0]["manifest_hash"],
        "aggregated_signatures": agg_sigs,
        "telemetry": agg_tel,
        "total_nodes": len(loaded_certs),
        "node_certificates": loaded_certs,
        "is_conditional": any_conditional,
        "conjecture": conjecture_info,
        "compositeness_witnesses": (all_comp_witnesses if all_comp_witnesses else None),
    }

    with open("meta_certificate.json", "w", encoding="utf-8") as f:
        json.dump(master_cert, f, indent=4)
    print("=== Master Meta-Certificate Generated: meta_certificate.json ===")
    if args.proof_tree:
        verify_proof_tree_fn(args.proof_tree, validator_bin=args.validator_bin)
    sys.exit(0)


def _check_rigor_profile(tel, min_rigor):
    """Print statistical verification profile and enforce min_rigor."""
    profile = tel.get("verification_profile")
    if profile:
        sampling_rate = profile.get("sampling_rate", 1.0)
        seed = profile.get("deterministic_seed", "N/A")
        confidence = sampling_rate * 100.0
        risk = (1.0 - sampling_rate) * 100.0
        print("\n--- Statistical Verification Profile ---")
        print(f"Sampling Rate: {sampling_rate:.4f} ({confidence:.2f}% Coverage)")
        print(f"Sampling Risk: {risk:.2f}%")
        print(f"Deterministic Seed: {seed}")

        if min_rigor > 0.0 and sampling_rate < min_rigor:
            print(
                f"ERROR: Certificate rigor ({sampling_rate}) is below the required minimum threshold ({min_rigor})."
            )
            sys.exit(1)
    else:
        print("\n--- Statistical Verification Profile ---")
        print("Status: Unknown Rigor")
        if min_rigor > 0.0:
            print(
                f"ERROR: Certificate lacks a verification profile, but a minimum rigor of {min_rigor} is required."
            )
            sys.exit(1)


def main() -> None:
    parser = build_arg_parser()
    args = parser.parse_args()

    verify_proof_tree_fn = resolve_verify_cert_attr(
        "verify_proof_tree_file", verify_proof_tree_file
    )
    if args.proof_tree and args.cert is None:
        verify_proof_tree_fn(args.proof_tree, validator_bin=args.validator_bin)
        sys.exit(0)

    allow_logic_mismatch = args.allow_logic_mismatch or (
        os.getenv("UALBF_ALLOW_LOGIC_MISMATCH", "").lower() in ("1", "true", "yes")
    )

    min_rigor = args.min_rigor
    if min_rigor is None:
        min_rigor = cli_util.get_env_var("UALBF_MIN_RIGOR", 0.0)

    allow_missing_sources = args.allow_missing_sources or cli_util.get_env_var(
        "UALBF_ALLOW_MISSING_SOURCES", False
    )

    certs = _resolve_cert_inputs(args.cert)

    if len(certs) == 1 and not os.path.isdir(certs[0]):
        _try_handle_single_meta_cert(
            certs[0], args, allow_missing_sources, allow_logic_mismatch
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

    if len(cert_files) > 1:
        _aggregate_node_certs(
            cert_files, args, allow_missing_sources, allow_logic_mismatch
        )

    verify_cert_fn = resolve_verify_cert_attr("verify_certificate", verify_certificate)
    verify_paths_fn = resolve_verify_cert_attr(
        "verify_telemetry_paths", verify_telemetry_paths
    )
    verify_trace_fn = resolve_verify_cert_attr("verify_trace_file", verify_trace_file)
    verify_sidecar_fn = resolve_verify_cert_attr(
        "verify_sidecar_file", verify_sidecar_file
    )

    cert = verify_cert_fn(
        cert_files[0],
        args.manifest,
        allow_missing_sources=allow_missing_sources,
        allow_logic_mismatch=allow_logic_mismatch,
    )
    verify_paths_fn([cert])
    tel = cert.get("telemetry", {})

    _check_rigor_profile(tel, min_rigor)

    trace_paths = args.trace if isinstance(args.trace, list) else [args.trace]
    if len(trace_paths) != 1:
        print(
            f"ERROR: Expected exactly one --trace file for a single certificate, got {len(trace_paths)}."
        )
        sys.exit(1)
    verify_trace_fn(
        cert,
        trace_paths[0],
        allow_conditional_traces=args.allow_conditional_traces,
        manifest_path=args.manifest,
    )

    verify_sidecar_fn(cert, args.sidecar)

    proof_tree_path = args.proof_tree or cert.get("proof_tree_path")
    if proof_tree_path:
        verify_proof_tree_fn(proof_tree_path, validator_bin=args.validator_bin)
