"""Shared fail-closed leaf audit pipeline across single, meta, and aggregation modes."""

import os
import sys
from collections.abc import Sequence

from cert_util import VerifiedManifestContext
from verifier_lib import resolve_verify_cert_attr
from verifier_lib.certificate import check_exhaustive_bounds
from verifier_lib.trace import (
    verify_meta_certificate_sidecars,
    verify_meta_certificate_traces,
    verify_sidecar_file,
    verify_trace_file,
)


def _check_rigor_profile(
    tel: dict,
    min_rigor: float,
    summary: dict | None = None,
    leaf_index: int | None = None,
) -> float | None:
    """Print statistical verification profile, enforce min_rigor, and return sampling_rate if present."""
    profile = tel.get("verification_profile")
    label = (
        f"Leaf certificate #{leaf_index}" if leaf_index is not None else "Certificate"
    )
    if isinstance(profile, dict) and profile:
        sampling_rate = profile.get("sampling_rate", 1.0)
        if not isinstance(sampling_rate, (int, float)) or isinstance(
            sampling_rate, bool
        ):
            print(
                f"ERROR: {label} has invalid non-numeric sampling_rate ({sampling_rate!r}).",
                file=sys.stderr,
            )
            sys.exit(1)
        rate = float(sampling_rate)
        seed = profile.get("deterministic_seed", "N/A")
        confidence = rate * 100.0
        risk = (1.0 - rate) * 100.0
        if summary is not None:
            summary["sampling_rate"] = rate
        header = (
            f"\n--- Statistical Verification Profile (Leaf #{leaf_index}) ---"
            if leaf_index is not None
            else "\n--- Statistical Verification Profile ---"
        )
        print(header)
        print(f"Sampling Rate: {rate:.4f} ({confidence:.2f}% Coverage)")
        print(f"Sampling Risk: {risk:.2f}%")
        print(f"Deterministic Seed: {seed}")

        if min_rigor > 0.0 and rate < min_rigor:
            print(
                f"ERROR: {label} rigor ({rate}) is below the required minimum threshold ({min_rigor}).",
                file=sys.stderr,
            )
            sys.exit(1)
        return rate

    header = (
        f"\n--- Statistical Verification Profile (Leaf #{leaf_index}) ---"
        if leaf_index is not None
        else "\n--- Statistical Verification Profile ---"
    )
    print(header)
    print("Status: Unknown Rigor")
    if min_rigor > 0.0:
        print(
            f"ERROR: {label} lacks a verification profile, but a minimum rigor of {min_rigor} is required.",
            file=sys.stderr,
        )
        sys.exit(1)
    return None


def audit_verified_certificates(
    certs: list[dict],
    *,
    min_rigor: float = 0.0,
    trace_paths: str | Sequence[str] = ("trace.jsonl",),
    sidecar_paths: str | Sequence[str] = ("overflow_sidecar.log",),
    allow_conditional_traces: bool = False,
    allow_truncated_bounds: bool = False,
    require_sidecar: bool = False,
    manifest_path: str | None = None,
    manifest_ctx: VerifiedManifestContext | None = None,
    summary: dict | None = None,
    single_mode: bool = False,
) -> None:
    """Execute fail-closed bound, rigor, trace, and sidecar audits for verified certificates."""
    if not certs:
        print(
            "ERROR: No verified certificates provided to audit pipeline.",
            file=sys.stderr,
        )
        sys.exit(1)

    check_bounds_fn = resolve_verify_cert_attr(
        "check_exhaustive_bounds", check_exhaustive_bounds
    )
    verify_trace_fn = resolve_verify_cert_attr("verify_trace_file", verify_trace_file)
    verify_meta_traces_fn = resolve_verify_cert_attr(
        "verify_meta_certificate_traces", verify_meta_certificate_traces
    )
    verify_sidecar_fn = resolve_verify_cert_attr(
        "verify_sidecar_file", verify_sidecar_file
    )
    verify_meta_sidecars_fn = resolve_verify_cert_attr(
        "verify_meta_certificate_sidecars", verify_meta_certificate_sidecars
    )

    is_multi = len(certs) > 1 or not single_mode
    leaf_rates: list[float] = []
    all_have_rates = True
    for idx, cert in enumerate(certs):
        tel = cert.get("telemetry", {}) if isinstance(cert, dict) else {}
        leaf_idx = idx if is_multi else None
        check_bounds_fn(
            tel,
            allow_truncated_bounds=allow_truncated_bounds,
            leaf_index=leaf_idx,
        )
        rate = _check_rigor_profile(
            tel,
            min_rigor,
            summary=summary if not is_multi else None,
            leaf_index=leaf_idx,
        )
        if rate is None:
            all_have_rates = False
        else:
            leaf_rates.append(rate)

    if is_multi and all_have_rates and leaf_rates and summary is not None:
        summary["sampling_rate"] = min(leaf_rates)

    trace_path_list = (
        [trace_paths] if isinstance(trace_paths, str) else list(trace_paths or [])
    )
    if summary is not None:
        summary["trace_paths"] = list(trace_path_list)

    if single_mode and len(certs) == 1:
        if len(trace_path_list) != 1:
            print(
                f"ERROR: Expected exactly one --trace file for a single certificate, got {len(trace_path_list)}."
            )
            sys.exit(1)
        if os.path.isdir(trace_path_list[0]):
            verify_meta_traces_fn(
                certs,
                trace_path_list,
                allow_conditional_traces=allow_conditional_traces,
                manifest_path=manifest_path,
                manifest_ctx=manifest_ctx,
            )
        else:
            verify_trace_fn(
                certs[0],
                trace_path_list[0],
                allow_conditional_traces=allow_conditional_traces,
                manifest_path=manifest_path,
                manifest_ctx=manifest_ctx,
            )
    else:
        verify_meta_traces_fn(
            certs,
            trace_path_list,
            allow_conditional_traces=allow_conditional_traces,
            manifest_path=manifest_path,
            manifest_ctx=manifest_ctx,
        )

    sidecar_path_list = (
        [sidecar_paths] if isinstance(sidecar_paths, str) else list(sidecar_paths or [])
    )
    if summary is not None:
        summary["sidecar_paths"] = list(sidecar_path_list)
        summary["sidecar_path"] = (
            sidecar_path_list[0]
            if len(sidecar_path_list) == 1
            else list(sidecar_path_list)
        )

    if (
        single_mode
        and len(certs) == 1
        and len(sidecar_path_list) == 1
        and not os.path.isdir(sidecar_path_list[0])
    ):
        verify_sidecar_fn(
            certs[0],
            sidecar_path_list[0],
            require_sidecar=require_sidecar,
        )
    else:
        verify_meta_sidecars_fn(
            certs,
            sidecar_path_list,
            require_sidecar=require_sidecar,
        )
