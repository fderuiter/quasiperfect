"""Recursive meta-certificate verification and candidate certificate discovery."""

import argparse
import fnmatch
import json
import os
import sys
from typing import Any

import cert_util
import cli_util
from cert_util import VerifiedManifestContext
from verifier_lib import resolve_verify_cert_attr
from verifier_lib.audit import audit_verified_certificates
from verifier_lib.certificate import (
    check_continuity,
    verify_certificate,
    verify_telemetry_paths,
)
from verifier_lib.manifest import build_verified_manifest_context
from verifier_lib.proof_tree import (
    _verify_combined_proof_tree,
    reconcile_proof_tree_bindings,
)

MAX_RECURSION_DEPTH = 5


def _load_meta_cert_input(meta_cert: str | dict[str, Any]) -> dict[str, Any]:
    """Load meta-certificate data from a file path or validate dict input."""
    if isinstance(meta_cert, str):
        try:
            cert_util.validate_file_size(meta_cert)
            return cli_util.load_json_file(
                meta_cert, description="meta-certificate", require_object=True
            )
        except cert_util.CertificateError as e:
            print(f"ERROR: {e}", file=sys.stderr)
            sys.exit(1)
        except cli_util.CLIInputError as e:
            print(str(e), file=sys.stderr)
            sys.exit(1)
    if isinstance(meta_cert, dict):
        return meta_cert
    msg = "ERROR: Meta-certificate must be a file path string or JSON object."
    print(msg, file=sys.stderr)
    raise cert_util.CertificateValidationError(msg)


def _warn_if_meta_conjectural(
    meta_cert_data: dict[str, Any], loaded_certs: list[Any]
) -> None:
    """Print warning banner if the meta-certificate or any child is conjectural."""
    is_conditional = meta_cert_data.get("is_conditional", False) or any(
        isinstance(c, dict) and c.get("is_conditional", False) for c in loaded_certs
    )
    conjecture = meta_cert_data.get("conjecture")
    if not conjecture:
        for c in loaded_certs:
            if isinstance(c, dict) and c.get("conjecture"):
                conjecture = c.get("conjecture")
                break
    if is_conditional or conjecture:
        conjecture_name = "Unknown"
        if conjecture:
            conjecture_name = conjecture.get("conjecture_name", "Unknown Conjecture")
        print("\n" + "!" * 80)
        print("! WARNING: THIS META-CERTIFICATE CONTAINS CONJECTURAL CERTIFICATES!")
        print(
            f"! Its validity is strictly conditional upon the unproven '{conjecture_name}'."
        )
        print("!" * 80 + "\n")


def _verify_node_entry(
    nc: Any,
    index: int,
    manifest_path: str,
    current_depth: int,
    max_depth: int,
    allow_missing_sources: bool,
    allow_logic_mismatch: bool,
    manifest_ctx: VerifiedManifestContext,
    allow_truncated_bounds: bool = False,
) -> list[dict[str, Any]]:
    """Verify a single entry in node_certificates and return a list of leaf certs."""
    verify_meta_fn = resolve_verify_cert_attr(
        "verify_meta_certificate", verify_meta_certificate
    )
    verify_cert_fn = resolve_verify_cert_attr("verify_certificate", verify_certificate)

    if isinstance(nc, dict) and "node_certificates" in nc:
        res = verify_meta_fn(
            nc,
            manifest_path,
            current_depth=current_depth + 1,
            max_depth=max_depth,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
            manifest_ctx=manifest_ctx,
            allow_truncated_bounds=allow_truncated_bounds,
        )
        if isinstance(res, list):
            return res
        if isinstance(res, dict):
            return [res]
        return []

    if isinstance(nc, str):
        try:
            cert_util.validate_file_size(nc)
            nc_data = cli_util.load_json_file(
                nc, description="node certificate", require_object=True
            )
        except cert_util.CertificateError as e:
            print(f"ERROR: {e}", file=sys.stderr)
            sys.exit(1)
        except cli_util.CLIInputError as e:
            print(str(e), file=sys.stderr)
            sys.exit(1)
        if isinstance(nc_data, dict) and "node_certificates" in nc_data:
            res = verify_meta_fn(
                nc_data,
                manifest_path,
                current_depth=current_depth + 1,
                max_depth=max_depth,
                allow_missing_sources=allow_missing_sources,
                allow_logic_mismatch=allow_logic_mismatch,
                manifest_ctx=manifest_ctx,
                allow_truncated_bounds=allow_truncated_bounds,
            )
            if isinstance(res, list):
                return res
            if isinstance(res, dict):
                return [res]
            return []
        verified_leaf = verify_cert_fn(
            nc,
            manifest_path,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
            manifest_ctx=manifest_ctx,
            cert_data=nc_data,
            allow_truncated_bounds=allow_truncated_bounds,
        )
        return [verified_leaf]

    if isinstance(nc, dict):
        verified_leaf = verify_cert_fn(
            None,
            manifest_path,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
            manifest_ctx=manifest_ctx,
            cert_data=nc,
            allow_truncated_bounds=allow_truncated_bounds,
        )
        return [verified_leaf]

    msg = f"ERROR: Invalid node certificate format at index {index}."
    print(msg, file=sys.stderr)
    raise cert_util.CertificateValidationError(msg)


def verify_meta_certificate(
    meta_cert: str | dict[str, Any],
    manifest_path: str,
    current_depth: int = 0,
    max_depth: int = MAX_RECURSION_DEPTH,
    allow_missing_sources: bool = False,
    allow_logic_mismatch: bool | None = None,
    manifest_ctx: VerifiedManifestContext | None = None,
    allow_truncated_bounds: bool = False,
) -> list[dict[str, Any]] | dict[str, Any]:
    """
    Recursively verifies a meta-certificate and its nested node certificates,
    tracking traversal depth and aborting if recursion depth exceeds max_depth (5 levels).
    """
    if current_depth > max_depth:
        msg = f"ERROR: Meta-certificate recursion depth ({current_depth}) exceeds maximum limit of {max_depth} levels."
        print(msg, file=sys.stderr)
        raise cert_util.CertificateValidationError(msg)

    meta_cert_data = _load_meta_cert_input(meta_cert)

    if allow_logic_mismatch is None:
        allow_logic_mismatch = cli_util.get_env_var("UALBF_ALLOW_LOGIC_MISMATCH", False)

    if manifest_ctx is None:
        build_ctx_fn = resolve_verify_cert_attr(
            "build_verified_manifest_context", build_verified_manifest_context
        )
        manifest_ctx = build_ctx_fn(
            manifest_path,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
        )

    if "node_certificates" not in meta_cert_data:
        verify_cert_fn = resolve_verify_cert_attr(
            "verify_certificate", verify_certificate
        )
        return verify_cert_fn(
            None,
            manifest_path,
            allow_missing_sources=allow_missing_sources,
            allow_logic_mismatch=allow_logic_mismatch,
            manifest_ctx=manifest_ctx,
            cert_data=meta_cert_data,
            allow_truncated_bounds=allow_truncated_bounds,
        )

    print(f"\n=== Verifying Meta-Certificate (Depth {current_depth}) ===")
    loaded_certs = meta_cert_data["node_certificates"]
    if not isinstance(loaded_certs, list):
        msg = "ERROR: 'node_certificates' field in meta-certificate must be a list."
        print(msg, file=sys.stderr)
        raise cert_util.CertificateValidationError(msg)

    _warn_if_meta_conjectural(meta_cert_data, loaded_certs)

    verified_leaf_certs = []
    for i, nc in enumerate(loaded_certs):
        verified_leaf_certs.extend(
            _verify_node_entry(
                nc,
                i,
                manifest_path,
                current_depth,
                max_depth,
                allow_missing_sources,
                allow_logic_mismatch,
                manifest_ctx,
                allow_truncated_bounds=allow_truncated_bounds,
            )
        )

    if current_depth == 0 and verified_leaf_certs:
        check_cont_fn = resolve_verify_cert_attr("check_continuity", check_continuity)
        verify_paths_fn = resolve_verify_cert_attr(
            "verify_telemetry_paths", verify_telemetry_paths
        )
        check_cont_fn(verified_leaf_certs)
        verify_paths_fn(verified_leaf_certs)

    cert_util.verify_meta_certificate_envelope(
        meta_cert_data,
        manifest_path,
        verified_leaf_certs,
        precomputed_manifest_hash=manifest_ctx.manifest_hash,
    )

    print("✓ Meta-certificate signature (composite) verified.")
    return verified_leaf_certs


def discover_candidate_certificates(search_dir: str = ".") -> list[str]:
    """
    Scans search_dir non-recursively for candidate JSON certificate files.
    Matches standard certificate naming patterns such as meta_certificate.json,
    certificate*.json, *_cert.json, or *_certificate.json. Excludes manifest files.
    """
    candidate_patterns = [
        "meta_certificate.json",
        "certificate*.json",
        "*_cert.json",
        "*_certificate.json",
    ]
    manifest_patterns = [
        "*manifest*.json",
    ]

    candidates = set()
    try:
        entries = os.listdir(search_dir)
    except Exception:
        return []

    for entry in entries:
        full_path = os.path.join(search_dir, entry)
        if os.path.isfile(full_path) and entry.endswith(".json"):
            if any(
                fnmatch.fnmatch(entry.lower(), m_pat) for m_pat in manifest_patterns
            ):
                continue

            for pat in candidate_patterns:
                if fnmatch.fnmatch(entry.lower(), pat):
                    candidates.add(entry)
                    break

    return sorted(list(candidates))


def _aggregate_node_certs(
    cert_files: list[str],
    args: argparse.Namespace,
    allow_missing_sources: bool,
    allow_logic_mismatch: bool,
    run_state: dict[str, Any],
    min_rigor: float = 0.0,
) -> None:
    """Verify multiple node certificates, audit all leaves, and emit meta_certificate.json."""
    run_state["mode"] = "aggregate"
    summary = run_state["summary"]
    print(f"\n--- Aggregating and Verifying {len(cert_files)} Node Certificates ---")
    build_ctx_fn = resolve_verify_cert_attr(
        "build_verified_manifest_context", build_verified_manifest_context
    )
    verify_cert_fn = resolve_verify_cert_attr("verify_certificate", verify_certificate)
    check_cont_fn = resolve_verify_cert_attr("check_continuity", check_continuity)
    verify_paths_fn = resolve_verify_cert_attr(
        "verify_telemetry_paths", verify_telemetry_paths
    )
    audit_fn = resolve_verify_cert_attr(
        "audit_verified_certificates", audit_verified_certificates
    )

    allow_truncated_bounds = bool(getattr(args, "allow_truncated_bounds", False))
    require_sidecar = bool(getattr(args, "require_sidecar", False))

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
            allow_truncated_bounds=allow_truncated_bounds,
        )
        for cf in cert_files
    ]

    check_cont_fn(loaded_certs)
    if getattr(args, "recovery_output", None) is not None:
        verify_paths_fn(loaded_certs, recovery_output_path=args.recovery_output)
    else:
        verify_paths_fn(loaded_certs)

    for bound_field in ("sieve_limit", "max_exponent"):
        first_val = loaded_certs[0]["telemetry"].get(bound_field)
        for idx, c in enumerate(loaded_certs[1:], start=1):
            curr_val = c["telemetry"].get(bound_field)
            if curr_val != first_val or type(curr_val) is not type(first_val):
                print(
                    f"ERROR: Aggregated node certificates have heterogeneous '{bound_field}' values "
                    f"(leaf 0: {first_val!r}, leaf {idx}: {curr_val!r}). Rejecting master certificate aggregation.",
                    file=sys.stderr,
                )
                sys.exit(1)

    audit_fn(
        loaded_certs,
        min_rigor=min_rigor,
        trace_paths=args.trace,
        sidecar_paths=args.sidecar,
        allow_conditional_traces=args.allow_conditional_traces,
        allow_truncated_bounds=allow_truncated_bounds,
        require_sidecar=require_sidecar,
        manifest_path=args.manifest,
        manifest_ctx=manifest_ctx,
        summary=summary,
        single_mode=False,
    )

    agg_tel = loaded_certs[0]["telemetry"].copy()
    for leaf_only_key in ("trace_hash", "sidecar_hash", "sidecar_log_digest"):
        agg_tel.pop(leaf_only_key, None)

    leaf_rates: list[float] = []
    all_have_profiles = True
    for c in loaded_certs:
        prof = c["telemetry"].get("verification_profile")
        if (
            isinstance(prof, dict)
            and "sampling_rate" in prof
            and isinstance(prof["sampling_rate"], (int, float))
            and not isinstance(prof["sampling_rate"], bool)
        ):
            leaf_rates.append(float(prof["sampling_rate"]))
        else:
            all_have_profiles = False
            break
    if all_have_profiles and leaf_rates:
        agg_profile = dict(loaded_certs[0]["telemetry"]["verification_profile"])
        agg_profile["sampling_rate"] = min(leaf_rates)
        agg_tel["verification_profile"] = agg_profile
    else:
        agg_tel.pop("verification_profile", None)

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
    assert agg_tel["math_interruptions"] == 0, (
        f"Aggregated math_interruptions must be 0, got {agg_tel['math_interruptions']}"
    )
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

    emb_path, emb_pt_sha, emb_bm_sha = reconcile_proof_tree_bindings(loaded_certs)
    agg_tel.pop("proof_tree_sha256", None)
    agg_tel.pop("bundle_manifest_sha256", None)
    if emb_pt_sha is not None:
        agg_tel["proof_tree_sha256"] = emb_pt_sha
    if emb_bm_sha is not None:
        agg_tel["bundle_manifest_sha256"] = emb_bm_sha

    master_cert: dict[str, Any] = {
        "meta_manifest_hash": loaded_certs[0]["manifest_hash"],
        "aggregated_signatures": agg_sigs,
        "telemetry": agg_tel,
        "total_nodes": len(loaded_certs),
        "node_certificates": loaded_certs,
        "is_conditional": any_conditional,
        "conjecture": conjecture_info,
        "compositeness_witnesses": (all_comp_witnesses if all_comp_witnesses else None),
    }
    if emb_path is not None:
        master_cert["proof_tree_path"] = emb_path
    if emb_pt_sha is not None:
        master_cert["proof_tree_sha256"] = emb_pt_sha
    if emb_bm_sha is not None:
        master_cert["bundle_manifest_sha256"] = emb_bm_sha

    try:
        cert_util.verify_meta_certificate_envelope(
            master_cert,
            args.manifest,
            loaded_certs,
            precomputed_manifest_hash=manifest_ctx.manifest_hash,
        )
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)

    with open("meta_certificate.json", "w", encoding="utf-8") as f:
        json.dump(master_cert, f, indent=4)
    print("=== Master Meta-Certificate Generated: meta_certificate.json ===")
    summary["total_nodes"] = len(loaded_certs)
    summary["target_min_log10"] = agg_tel["target_min_log10"]
    summary["target_max_log10"] = agg_tel["target_max_log10"]
    summary["output_path"] = "meta_certificate.json"
    _verify_combined_proof_tree(
        args,
        summary,
        embedded_proof_tree_path=emb_path,
        embedded_proof_tree_sha256=emb_pt_sha,
        embedded_bundle_manifest_sha256=emb_bm_sha,
    )
    sys.exit(0)
