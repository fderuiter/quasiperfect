"""Recursive meta-certificate verification and candidate certificate discovery."""

import fnmatch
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

MAX_RECURSION_DEPTH = 5


def _load_meta_cert_input(meta_cert):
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


def _warn_if_meta_conjectural(meta_cert_data, loaded_certs):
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
    nc,
    index,
    manifest_path,
    current_depth,
    max_depth,
    allow_missing_sources,
    allow_logic_mismatch,
    manifest_ctx,
):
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
        )
        return [verified_leaf]

    msg = f"ERROR: Invalid node certificate format at index {index}."
    print(msg, file=sys.stderr)
    raise cert_util.CertificateValidationError(msg)


def verify_meta_certificate(
    meta_cert,
    manifest_path,
    current_depth=0,
    max_depth=MAX_RECURSION_DEPTH,
    allow_missing_sources=False,
    allow_logic_mismatch=None,
    manifest_ctx=None,
):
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
        allow_logic_mismatch = os.getenv("UALBF_ALLOW_LOGIC_MISMATCH", "").lower() in (
            "1",
            "true",
            "yes",
        )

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


def discover_candidate_certificates(search_dir="."):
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
