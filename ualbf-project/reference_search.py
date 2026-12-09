#!/usr/bin/env python3
"""Thin CLI and public re-export facade for the pure-Python exact reference search.

Delegates implementation to `reference_search_lib` while preserving all CLI flags,
exit codes, public/test symbols, and monkeypatch targets. Strictly outside the
Trusted Computing Base (TCB) defined in `ualbf-project/TCB.md`.
"""

from __future__ import annotations

import sys

import verify_cert
from reference_search_lib.bounds import (
    LastPrimeSolution,
    abundancy_limit_cutoff,
    bound_next_prime,
    max_exponent_for_prime,
    max_remaining_prime_count,
    solve_last_prime_quadratic,
    solve_last_prime_tail,
)
from reference_search_lib.cli import build_arg_parser, main, parse_bound
from reference_search_lib.dfs import (
    SearchSummary,
    _touchard_mod24_dead,
    run_reference_search,
)
from reference_search_lib.factorization import (
    _DETERMINISTIC_MR_BASES,
    DEFAULT_MAX_FACTOR_STEPS,
    DETERMINISTIC_PRIMALITY_LIMIT,
    FactorizationError,
    ReferenceSearchError,
    ResourceLimitError,
    _pollard_rho_brent,
    factor_integer_verified,
    find_bad_mod8_prime_factor_verified,
    format_branch_prefix,
    is_prime_deterministic,
    make_sigma_and_bad_mod8_cache,
    sieve_odd_primes,
    sigma_int_verified,
    sigma_prime_power,
)
from reference_search_lib.proof_tree import (
    DEFAULT_BIPARTITION_THRESHOLD,
    PRASAD_SUNITHA_PROOF_BOUND,
    _bipartition_leaf_reason,
    _leaf_node,
    _write_tree_json_iterative,
    emit_proof_tree,
    write_proof_tree_json,
)
from reference_search_lib.verifier import (
    _format_verify_path,
    verify_tree_locally,
)

__all__ = [
    "DEFAULT_BIPARTITION_THRESHOLD",
    "DEFAULT_MAX_FACTOR_STEPS",
    "DETERMINISTIC_PRIMALITY_LIMIT",
    "FactorizationError",
    "LastPrimeSolution",
    "PRASAD_SUNITHA_PROOF_BOUND",
    "ReferenceSearchError",
    "ResourceLimitError",
    "SearchSummary",
    "_DETERMINISTIC_MR_BASES",
    "_bipartition_leaf_reason",
    "_format_verify_path",
    "_leaf_node",
    "_pollard_rho_brent",
    "_touchard_mod24_dead",
    "_write_tree_json_iterative",
    "abundancy_limit_cutoff",
    "bound_next_prime",
    "build_arg_parser",
    "emit_proof_tree",
    "factor_integer_verified",
    "find_bad_mod8_prime_factor_verified",
    "format_branch_prefix",
    "is_prime_deterministic",
    "main",
    "make_sigma_and_bad_mod8_cache",
    "max_exponent_for_prime",
    "max_remaining_prime_count",
    "parse_bound",
    "run_reference_search",
    "sieve_odd_primes",
    "sigma_int_verified",
    "sigma_prime_power",
    "solve_last_prime_quadratic",
    "solve_last_prime_tail",
    "verify_cert",
    "verify_tree_locally",
    "write_proof_tree_json",
]

if __name__ == "__main__":
    sys.exit(main())
