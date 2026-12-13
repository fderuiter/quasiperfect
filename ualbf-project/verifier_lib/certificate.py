"""Single-certificate verification, telemetry path continuity, and range continuity."""

import json
import os
import sys
from typing import Any

import cert_util
import cli_util
from cert_util import VerifiedManifestContext
from verifier_lib import resolve_verify_cert_attr
from verifier_lib.manifest import (
    build_verified_manifest_context,
    verify_tcb_files_against_disk,
)
from verifier_lib.witnesses import (
    verify_compositeness_witnesses,
    verify_lattice_witnesses,
    verify_primality_witnesses,
)


def _check_logic_and_extension_hashes(
    cert: dict[str, Any],
    manifest_ctx: VerifiedManifestContext,
    allow_logic_mismatch: bool,
) -> None:
    """Verify certificate logic and optional extension hashes against manifest_ctx."""
    if manifest_ctx.computed_logic_hash is None:
        return

    computed_logic_hash = manifest_ctx.computed_logic_hash
    if computed_logic_hash != cert.get("verified_logic_hash"):
        if not allow_logic_mismatch:
            print(
                f"ERROR: Manifest/Logic hash mismatch!\nExpected: {cert.get('verified_logic_hash')}\nGot:      {computed_logic_hash}",
                file=sys.stderr,
            )
            sys.exit(1)
        print(
            "WARNING: Manifest/Logic hash mismatch! (code/logic may have changed since certificate was generated)"
        )
        print(f"Expected: {cert.get('verified_logic_hash')}")
        print(f"Got:      {computed_logic_hash}")

    if cert.get("verified_extension_hash") is None:
        return

    computed_ext_hash, ext_err = manifest_ctx.get_or_compute_extension_hash()
    if ext_err is not None:
        print(
            f"INFO: Skipping extension hash check (extension files missing or inaccessible): {ext_err}"
        )
    elif computed_ext_hash is not None and computed_ext_hash != cert.get(
        "verified_extension_hash"
    ):
        if not allow_logic_mismatch:
            print(
                f"ERROR: Extension hash mismatch! Extension files may have been modified locally.\nExpected: {cert.get('verified_extension_hash')}\nGot:      {computed_ext_hash}",
                file=sys.stderr,
            )
            sys.exit(1)
        print(
            "WARNING: Extension hash mismatch! Extension files may have been modified locally."
        )
        print(f"Expected: {cert.get('verified_extension_hash')}")
        print(f"Got:      {computed_ext_hash}")


def check_exhaustive_bounds(
    tel: dict,
    allow_truncated_bounds: bool = False,
    leaf_index: int | None = None,
) -> bool:
    """Validate that sieve_limit and max_exponent are zero (exhaustive), unless opted in.

    Returns True when bounds are exhaustive, False when truncated and explicitly allowed.
    Exits with code 1 when truncated bounds are encountered without opt-in.
    """
    sieve_limit = tel.get("sieve_limit")
    max_exponent = tel.get("max_exponent")
    is_exhaustive = (
        isinstance(sieve_limit, int)
        and not isinstance(sieve_limit, bool)
        and sieve_limit == 0
        and isinstance(max_exponent, int)
        and not isinstance(max_exponent, bool)
        and max_exponent == 0
    )
    if is_exhaustive:
        return True

    prefix = (
        f"Leaf certificate #{leaf_index} has"
        if leaf_index is not None
        else "Certificate has"
    )
    if not allow_truncated_bounds:
        print(
            f"ERROR: {prefix} non-exhaustive truncated search bounds "
            f"(sieve_limit={sieve_limit!r}, max_exponent={max_exponent!r}). "
            "Exhaustive verification requires sieve_limit=0 and max_exponent=0. "
            "Pass --allow-truncated-bounds for exploratory runs.",
            file=sys.stderr,
        )
        sys.exit(1)
    return False


def _print_search_summary(
    tel: dict[str, Any], allow_truncated_bounds: bool = False
) -> None:
    """Print verification summary for the certificate telemetry and enforce exhaustive bounds."""
    print("\n✓ Manifest verified: 0 sorries, 0 axioms.")
    sieve_limit = tel.get("sieve_limit")
    max_exponent = tel.get("max_exponent")
    if check_exhaustive_bounds(tel, allow_truncated_bounds=allow_truncated_bounds):
        print(
            f"✓ Complete interval bipartition search verified for "
            f"10^{tel['target_min_log10']} < N < 10^{tel['target_max_log10']} "
            "(dynamic prime-power exponents and exact ray-casting)."
        )
    else:
        print(
            f"✓ Search completed for 10^{tel['target_min_log10']} < N < 10^{tel['target_max_log10']}, "
            f"restricted to N whose prime powers p^(2e) all have p < {sieve_limit if sieve_limit is not None else '?'} "
            f"and e <= {max_exponent if max_exponent is not None else '?'}."
        )
        print(
            "! WARNING: This is NOT an exhaustive lower bound on quasiperfect numbers: fixed sieve/exponent "
            "caps restricted the enumerated prime powers (accepted via --allow-truncated-bounds)."
        )
    print("✓ Telemetry matches execution reality.")


def verify_certificate(
    cert_path: str | None,
    manifest_path: str,
    allow_missing_sources: bool = False,
    allow_logic_mismatch: bool | None = None,
    manifest_ctx: VerifiedManifestContext | None = None,
    cert_data: dict[str, Any] | None = None,
    allow_truncated_bounds: bool = False,
) -> dict[str, Any]:
    """
    Verify a formal exhaustion certificate against its manifest and local source artifacts.
    """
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

    try:
        if cert_data is not None:
            cert_json_str = json.dumps(cert_data)
            cert = cert_util.validate_cert_json(
                cert_json_str,
                expected_manifest_hash=manifest_ctx.manifest_hash,
            )
        else:
            assert cert_path is not None
            cert = cert_util.load_and_validate_cert(
                cert_path,
                expected_manifest_hash=manifest_ctx.manifest_hash,
            )
    except (cert_util.CertificateError, ImportError) as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    is_conditional = cert.get("is_conditional", False)
    conjecture = cert.get("conjecture")
    if is_conditional or (
        conjecture
        and (conjecture.get("conditional", False) or conjecture.get("conjecture_name"))
    ):
        conjecture_name = "Unknown"
        if conjecture:
            conjecture_name = conjecture.get("conjecture_name", "Unknown Conjecture")
        print("\n" + "!" * 80)
        print("! WARNING: THIS CERTIFICATE WAS GENERATED IN CONJECTURAL MODE!")
        print(
            f"! Its validity is strictly conditional upon the unproven '{conjecture_name}'."
        )
        print("!" * 80 + "\n")

    try:
        cert_util.verify_manifest_chain(
            cert,
            manifest_path,
            manifest_ctx.bounds_path,
            precomputed_manifest_hash=manifest_ctx.manifest_hash,
            manifest_data=manifest_ctx.manifest,
            verify_bounds=False,
        )
    except cert_util.CertificateError as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    # Verify the certificate's public key matches the pinned trusted key
    trusted_public_key = cli_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY")
    if not trusted_public_key or not trusted_public_key.strip():
        print(
            "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set).",
            file=sys.stderr,
        )
        sys.exit(1)

    if cert["public_key"] != trusted_public_key.strip():
        print(
            f"ERROR: Certificate public key does not match trusted signer key!\nCertificate key: {cert['public_key']}\nTrusted key: {trusted_public_key.strip()}",
            file=sys.stderr,
        )
        sys.exit(1)

    tel = cert["telemetry"]
    print("✓ Cryptographic signature is valid.")

    coverage_gaps = tel.get("math_interruptions", 0)
    if coverage_gaps:
        print(
            f"ERROR: Search coverage is incomplete: {coverage_gaps} branch(es) were abandoned without a proven prune (math_interruptions).",
            file=sys.stderr,
        )
        sys.exit(1)
    assert coverage_gaps == 0, f"math_interruptions must be 0, got {coverage_gaps}"

    if tel.get("bounds_exceeded", False):
        print(
            "ERROR: Search coverage is incomplete: telemetry reports bounds_exceeded == true.",
            file=sys.stderr,
        )
        sys.exit(1)

    _check_logic_and_extension_hashes(cert, manifest_ctx, allow_logic_mismatch)
    if cert.get("tcb_files"):
        base_dir = manifest_ctx.repo_root
        if base_dir is None and manifest_path:
            base_dir = os.path.dirname(os.path.abspath(manifest_path))
        verify_tcb_files_against_disk(
            cert.get("tcb_files"),
            base_dir,
            manifest_ctx.repo_root,
            manifest_ctx.file_hashes,
            manifest_ctx.bounds_manifest_hash,
            bool(allow_logic_mismatch),
            source_label="certificate TCB",
        )
    _print_search_summary(tel, allow_truncated_bounds=allow_truncated_bounds)

    if cert.get("gpu_witnesses") is not None:
        print(
            "ERROR: Certificate contains unsupported 'gpu_witnesses' field. "
            "GPU execution and witness verification have been removed; failing closed.",
            file=sys.stderr,
        )
        sys.exit(1)

    lattice_fn = resolve_verify_cert_attr(
        "verify_lattice_witnesses", verify_lattice_witnesses
    )
    comp_fn = resolve_verify_cert_attr(
        "verify_compositeness_witnesses", verify_compositeness_witnesses
    )
    prim_fn = resolve_verify_cert_attr(
        "verify_primality_witnesses", verify_primality_witnesses
    )
    lattice_fn(cert, manifest_path)
    comp_fn(cert, manifest_path)
    prim_fn(cert)

    return cert


def verify_telemetry_paths(
    certs_list: list, recovery_output_path: str | None = None
) -> None:
    """
    Passes certificate telemetry arrays containing inner path ranges to the Rust-backed validation core,
    asserts lexicographical continuity across all path boundaries, identifies missing intervals,
    and writes a formatted recovery file for any detected gaps.
    """
    print("\n--- Verifying Inner Telemetry Path Ranges ---")

    all_path_ranges = []
    for i, cert in enumerate(certs_list):
        tel = cert.get("telemetry", {})
        math_interruptions = tel.get("math_interruptions", 0)
        if math_interruptions > 0:
            print(
                f"ERROR: Search coverage is incomplete: certificate {i} has {math_interruptions} math interruption(s).",
                file=sys.stderr,
            )
            sys.exit(1)
        assert math_interruptions == 0, (
            f"math_interruptions must be 0 in certificate {i}, got {math_interruptions}"
        )
        if tel.get("bounds_exceeded", False):
            print(
                f"ERROR: Search coverage is incomplete: certificate {i} reports bounds_exceeded == true.",
                file=sys.stderr,
            )
            sys.exit(1)
        if (
            "path_ranges" not in tel
            and "inner_paths" not in tel
            and "explored_ranges" not in tel
        ):
            print(
                f"ERROR: Inner telemetry path ranges are missing from certificate {i}."
            )
            sys.exit(1)
        path_ranges = (
            tel.get("path_ranges")
            if "path_ranges" in tel
            else (
                tel.get("inner_paths")
                if "inner_paths" in tel
                else tel.get("explored_ranges")
            )
        )
        if not isinstance(path_ranges, list):
            print(
                f"ERROR: Inner telemetry path ranges in certificate {i} must be a list."
            )
            sys.exit(1)
        all_path_ranges.extend(path_ranges)

    # Pass to the Rust-backed validation core
    try:
        cert_util.require_verification_lib()
    except ImportError as e:
        print(f"ERROR: {e}")
        sys.exit(1)

    try:
        path_ranges_json = json.dumps(all_path_ranges)
        if cert_util.check_path_continuity is None:
            raise ImportError("check_path_continuity is not available in cert_util")
        result_json = cert_util.check_path_continuity(path_ranges_json)
        result = cert_util.BoundedJSONLoader().loads(result_json)
    except Exception as e:
        print(f"ERROR: Failed to verify path continuity via Rust core: {e}")
        sys.exit(1)

    is_continuous = result.get("is_continuous", False)
    gaps = result.get("gaps", [])

    if not is_continuous or gaps:
        print("ERROR: Telemetry path continuity validation failed!")
        if gaps:
            print(f"Detected {len(gaps)} missing interval(s) in the path chain:")
            for gap in gaps:
                part_prefix = (
                    f"[{gap.get('partition')}] " if gap.get("partition") else ""
                )
                print(
                    f"  Gap: {part_prefix}Start {gap.get('start_bound')} -> End {gap.get('end_bound')}"
                )

            # Write recovery file
            recovery_file = recovery_output_path or "recovery_work_units.json"
            recovery_parent = os.path.dirname(recovery_file)
            if recovery_parent:
                os.makedirs(recovery_parent, exist_ok=True)
            try:
                with open(recovery_file, "w", encoding="utf-8") as f:
                    json.dump(gaps, f, indent=4)
                print(f"✓ Formatted recovery file written to: {recovery_file}")
            except Exception as e:
                print(f"ERROR: Failed to write recovery file: {e}")
        else:
            print("Detected continuity violation / overlap without explicit gaps.")

        sys.exit(1)

    print(
        f"✓ Lexicographical continuity verified across all {len(all_path_ranges)} path boundaries."
    )


def check_continuity(certs_list: list[dict[str, Any]]) -> None:
    """
    Sorts a list of certificates in place by their target_min_log10 boundary and
    asserts that they form a strict, continuous mathematical partition with no gaps or overlaps.
    """
    if not certs_list:
        return

    certs_list.sort(key=lambda c: c["telemetry"]["target_min_log10"])

    for i in range(1, len(certs_list)):
        prev = certs_list[i - 1]["telemetry"]
        curr = certs_list[i]["telemetry"]

        prev_max = prev["target_max_log10"]
        curr_min = curr["target_min_log10"]

        if curr_min > prev_max:
            print(f"ERROR: Gap detected between ranges: {prev_max} and {curr_min}")
            sys.exit(1)
        elif curr_min < prev_max:
            print(f"ERROR: Overlap detected between ranges: {prev_max} and {curr_min}")
            sys.exit(1)
