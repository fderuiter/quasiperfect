#!/usr/bin/env python3
"""Thin CLI and public re-export facade for UALBF certificate verification."""

import subprocess

import cert_util  # noqa: F401  (re-exported for test monkeypatching)
import cli_util
import hash_util  # noqa: F401  (re-exported for test monkeypatching)
import lean_util  # noqa: F401  (re-exported for test monkeypatching)
from cert_util import VerifiedManifestContext
from verifier_lib.audit import (
    _check_rigor_profile,
    audit_verified_certificates,
)
from verifier_lib.certificate import (
    check_continuity,
    check_exhaustive_bounds,
    verify_certificate,
    verify_telemetry_paths,
)
from verifier_lib.cli import build_arg_parser, main, parse_args
from verifier_lib.cli_json import (
    _classify_verify_cert_exit_code,
    _extract_diagnostics,
)
from verifier_lib.manifest import build_verified_manifest_context
from verifier_lib.meta import (
    MAX_RECURSION_DEPTH,
    discover_candidate_certificates,
    verify_meta_certificate,
)
from verifier_lib.proof_tree import (
    _build_validator_env,
    find_lean_validator,
    verify_proof_tree_bundle,
    verify_proof_tree_file,
)
from verifier_lib.trace import (
    NON_PRUNING_DIAGNOSTIC_REASONS,
    _canonicalize_and_parse_trace,
    _extract_proven_manifest_theorems,
    _load_proven_manifest_theorems,
    _partition_sort_rank,
    _strip_lean_comments,
    canonicalize_trace,
    verify_meta_certificate_sidecars,
    verify_meta_certificate_traces,
    verify_sidecar_file,
    verify_sidecar_resolution_bundle,
    verify_trace_file,
)
from verifier_lib.witnesses import (
    verify_compositeness_witnesses,
    verify_lattice_witnesses,
    verify_primality_witnesses,
)

# Pinned trusted signer public key (resolved at verification time via env_util,
# kept as a module attribute for backwards-compatible test patching)
TRUSTED_PUBLIC_KEY: str | None = None

__all__ = [
    "MAX_RECURSION_DEPTH",
    "NON_PRUNING_DIAGNOSTIC_REASONS",
    "TRUSTED_PUBLIC_KEY",
    "VerifiedManifestContext",
    "_build_validator_env",
    "_canonicalize_and_parse_trace",
    "_check_rigor_profile",
    "_classify_verify_cert_exit_code",
    "_extract_diagnostics",
    "_extract_proven_manifest_theorems",
    "_load_proven_manifest_theorems",
    "_partition_sort_rank",
    "_strip_lean_comments",
    "audit_verified_certificates",
    "build_arg_parser",
    "build_verified_manifest_context",
    "canonicalize_trace",
    "check_continuity",
    "check_exhaustive_bounds",
    "discover_candidate_certificates",
    "find_lean_validator",
    "main",
    "parse_args",
    "subprocess",
    "verify_certificate",
    "verify_compositeness_witnesses",
    "verify_lattice_witnesses",
    "verify_meta_certificate",
    "verify_meta_certificate_sidecars",
    "verify_meta_certificate_traces",
    "verify_primality_witnesses",
    "verify_proof_tree_bundle",
    "verify_proof_tree_file",
    "verify_sidecar_file",
    "verify_sidecar_resolution_bundle",
    "verify_telemetry_paths",
    "verify_trace_file",
]

if __name__ == "__main__":
    cli_util.run_cli(main)
