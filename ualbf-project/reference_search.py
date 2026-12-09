#!/usr/bin/env python3
"""
Pure-Python exact reference search for quasiperfect numbers with Lean 4
proof-tree certificate emission.

This module is strictly outside the Trusted Computing Base (TCB) defined in
`ualbf-project/TCB.md`. All arithmetic for bounds, abundancy indices, exponent
cutoffs, and quadratic discriminants uses exact Python `int` and
`fractions.Fraction` values—never floating-point inequalities.

Every prime-power divisor sum `sigma(p^(2e))` is factored and verified via
exact division, deterministic primality checks, and exact product
reconstruction. Any unfactored remainder or resource limit breach immediately
aborts with an explicit error (fail-closed; no silent branch drops).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import tempfile
from bisect import bisect_right
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, TextIO

import verify_cert

# Deterministic Miller-Rabin bases proven exact for all n < 3_317_044_064_679_887_385_961_981
# (Sorenson & Webster, 2015). Above this threshold we fail closed rather than
# relying on a probabilistic primality test.
_DETERMINISTIC_MR_BASES: tuple[int, ...] = (
    2,
    3,
    5,
    7,
    11,
    13,
    17,
    19,
    23,
    29,
    31,
    37,
)
DETERMINISTIC_PRIMALITY_LIMIT: int = 3_317_044_064_679_887_385_961_981

# Prasad-Sunitha proven lower bound on omega(N) when gcd(N, 15) = 1
# (matching `UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND`).
PRASAD_SUNITHA_PROOF_BOUND: int = 15

# Default suffix threshold matching `ualbf-project/rust-engine/src/dfs_tree.rs`.
DEFAULT_BIPARTITION_THRESHOLD: int = 64

# Default step limit for verified factorization of sigma(p^(2e)).
DEFAULT_MAX_FACTOR_STEPS: int = 200_000


class ReferenceSearchError(RuntimeError):
    """Base error raised by the exact reference search on fail-closed abort."""


class FactorizationError(ReferenceSearchError):
    """Raised when `sigma(p^(2e))` factorization fails or cannot be certified."""

    def __init__(
        self,
        message: str,
        *,
        value: int,
        remainder: int,
        prefix: str = "1",
    ) -> None:
        self.value = value
        self.remainder = remainder
        self.prefix = prefix
        super().__init__(
            f"{message} (unfactored_integer={value}, remainder={remainder}, "
            f"branch_prefix={prefix})"
        )


class ResourceLimitError(ReferenceSearchError):
    """Raised when a configured search resource limit (e.g. node budget) is exceeded."""

    def __init__(
        self,
        message: str,
        *,
        limit: int,
        prefix: str = "1",
    ) -> None:
        self.limit = limit
        self.prefix = prefix
        super().__init__(f"{message} (limit={limit}, branch_prefix={prefix})")


def format_branch_prefix(exact_vals: Iterable[tuple[int, int]]) -> str:
    """Format an exact prime-power assignment list as a readable prefix string."""
    items = sorted(exact_vals)
    if not items:
        return "1"
    return " * ".join(f"{p}^{2 * e}" for p, e in items)


def is_prime_deterministic(n: int, *, prefix: str = "1") -> bool:
    """
    Deterministic primality test for non-negative integers.

    Uses trial division for small values and the proven 12-base deterministic
    Miller-Rabin test for `n < DETERMINISTIC_PRIMALITY_LIMIT`. Fails closed
    with `FactorizationError` if `n >= DETERMINISTIC_PRIMALITY_LIMIT`.
    """
    if n < 2:
        return False
    for small in _DETERMINISTIC_MR_BASES:
        if n == small:
            return True
        if n % small == 0:
            return False
    if n < 41 * 41:
        return True
    if n >= DETERMINISTIC_PRIMALITY_LIMIT:
        raise FactorizationError(
            "Cannot deterministically certify primality above 12-base Miller-Rabin bound",
            value=n,
            remainder=n,
            prefix=prefix,
        )

    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1

    for a in _DETERMINISTIC_MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        witness_composite = True
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                witness_composite = False
                break
        if witness_composite:
            return False
    return True


def sieve_odd_primes(limit: int) -> list[int]:
    """Return all odd primes `p <= limit` in ascending order using an exact sieve."""
    if limit < 3:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    root = math.isqrt(limit)
    for i in range(2, root + 1):
        if is_p[i]:
            start = i * i
            is_p[start : limit + 1 : i] = b"\x00" * ((limit - start) // i + 1)
    return [p for p in range(3, limit + 1, 2) if is_p[p]]


def sigma_prime_power(p: int, k: int) -> int:
    """Compute `sigma(p^k) = 1 + p + ... + p^k` via exact Horner evaluation."""
    if p < 2 or k < 0:
        raise ValueError(f"Invalid prime power arguments: p={p}, k={k}")
    acc = 1
    for _ in range(k):
        acc = acc * p + 1
    return acc


def _pollard_rho_brent(
    n: int,
    *,
    remaining_steps: list[int],
    original_value: int,
    prefix: str,
) -> int:
    """Find a non-trivial factor of composite odd `n` using Brent's Pollard rho."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3

    c = 1
    while c < n:
        if remaining_steps[0] <= 0:
            raise FactorizationError(
                "Factorization step budget exhausted during Pollard rho",
                value=original_value,
                remainder=n,
                prefix=prefix,
            )
        y = 2
        r = 1
        q = 1
        g = 1
        ys = y
        x = y
        m = 128

        while g == 1:
            x = y
            for _ in range(r):
                remaining_steps[0] -= 1
                if remaining_steps[0] <= 0:
                    raise FactorizationError(
                        "Factorization step budget exhausted during Pollard rho",
                        value=original_value,
                        remainder=n,
                        prefix=prefix,
                    )
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                step_count = min(m, r - k)
                for _ in range(step_count):
                    remaining_steps[0] -= 1
                    if remaining_steps[0] <= 0:
                        raise FactorizationError(
                            "Factorization step budget exhausted during Pollard rho",
                            value=original_value,
                            remainder=n,
                            prefix=prefix,
                        )
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
            r <<= 1

        if g == n:
            while True:
                remaining_steps[0] -= 1
                if remaining_steps[0] <= 0:
                    raise FactorizationError(
                        "Factorization step budget exhausted during Pollard rho backtrack",
                        value=original_value,
                        remainder=n,
                        prefix=prefix,
                    )
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break

        if 1 < g < n:
            return g
        c += 1

    raise FactorizationError(
        "Pollard rho failed to split composite integer",
        value=original_value,
        remainder=n,
        prefix=prefix,
    )


def factor_integer_verified(
    n: int,
    *,
    max_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    trial_limit: int = 10_000,
    prefix: str = "1",
) -> dict[int, int]:
    """
    Completely factor positive integer `n` and verify every factor.

    Verification guarantees:
    1. Every emitted prime factor `q` divides `n` exactly (`n % q == 0`).
    2. Every emitted prime factor `q` passes `is_prime_deterministic(q)`.
    3. The exact product `prod(q ** a)` equals `n`.

    Raises `FactorizationError` immediately on any unfactored remainder or
    resource limit breach.
    """
    if n < 1:
        raise ValueError(f"Cannot factor non-positive integer {n}")
    if max_steps < 1:
        raise FactorizationError(
            "Invalid non-positive factorization step budget",
            value=n,
            remainder=n,
            prefix=prefix,
        )
    if n == 1:
        return {}

    remaining_steps = [max_steps]
    factors: dict[int, int] = {}
    rem = n

    # Trial division by 2 and odd divisors up to trial_limit.
    while rem % 2 == 0:
        factors[2] = factors.get(2, 0) + 1
        rem //= 2

    d = 3
    while d <= trial_limit and d * d <= rem:
        remaining_steps[0] -= 1
        if remaining_steps[0] <= 0:
            raise FactorizationError(
                "Factorization step budget exhausted during trial division",
                value=n,
                remainder=rem,
                prefix=prefix,
            )
        if rem % d == 0:
            exp = 0
            while rem % d == 0:
                rem //= d
                exp += 1
            factors[d] = factors.get(d, 0) + exp
        d += 2

    # Recursively split any remaining composite cofactor with Pollard's rho.
    pending: list[int] = [rem] if rem > 1 else []
    while pending:
        curr = pending.pop()
        if curr == 1:
            continue
        if is_prime_deterministic(curr, prefix=prefix):
            factors[curr] = factors.get(curr, 0) + 1
            continue
        divisor = _pollard_rho_brent(
            curr,
            remaining_steps=remaining_steps,
            original_value=n,
            prefix=prefix,
        )
        if divisor <= 1 or divisor >= curr or curr % divisor != 0:
            raise FactorizationError(
                "Internal factorizer produced invalid divisor",
                value=n,
                remainder=curr,
                prefix=prefix,
            )
        pending.append(divisor)
        pending.append(curr // divisor)

    # Mandatory independent verification of every prime factor and exact product.
    reconstructed = 1
    for prime, exp in factors.items():
        if exp < 1 or n % prime != 0:
            raise FactorizationError(
                "Factor verification failed exact divisibility check",
                value=n,
                remainder=prime,
                prefix=prefix,
            )
        if not is_prime_deterministic(prime, prefix=prefix):
            raise FactorizationError(
                "Factor verification failed deterministic primality check",
                value=n,
                remainder=prime,
                prefix=prefix,
            )
        reconstructed *= prime**exp

    if reconstructed != n:
        raise FactorizationError(
            "Factor verification failed exact product reconstruction",
            value=n,
            remainder=n // math.gcd(n, reconstructed),
            prefix=prefix,
        )

    return dict(sorted(factors.items()))


def sigma_int_verified(
    n: int,
    *,
    max_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    prefix: str = "1",
) -> int:
    """Compute exact `sigma(n)` via verified prime factorization."""
    if n < 1:
        raise ValueError(f"sigma requires positive integer, got {n}")
    if n == 1:
        return 1
    factors = factor_integer_verified(n, max_steps=max_steps, prefix=prefix)
    total = 1
    for p, exp in factors.items():
        total *= sigma_prime_power(p, exp)
    return total


def find_bad_mod8_prime_factor_verified(
    s: int,
    *,
    max_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    prefix: str = "1",
    factor_fn: Callable[..., dict[int, int]] = factor_integer_verified,
) -> int | None:
    """
    Factor `s = sigma(p^(2e))` with verified factorization and return the
    smallest odd prime factor `q` with `q % 8 in (5, 7)`, or `None`.

    Always completely factors and verifies `s` so factorization failures
    never go unnoticed.
    """
    factors = factor_fn(s, max_steps=max_steps, prefix=prefix)
    for q in sorted(factors):
        if q != 2 and (q % 8 == 5 or q % 8 == 7):
            return q
    return None


# ---------------------------------------------------------------------------
# Exact int / Fraction Abundancy, Exponent Cutoff, and Last-Prime Primitives
# ---------------------------------------------------------------------------


def max_remaining_prime_count(budget: int, min_prime: int) -> int:
    """
    Return the exact largest integer `k >= 0` such that `min_prime^(2k) <= budget`.

    This is the exact integer equivalent of `floor(log(B / N_L) / (2 * log(p)))`
    with zero floating-point arithmetic.
    """
    if budget < 1 or min_prime < 2:
        return 0
    step = min_prime * min_prime
    k = 0
    prod = 1
    while prod * step <= budget:
        prod *= step
        k += 1
    return k


def bound_next_prime(
    prefix_prod: int,
    sigma_prefix: int,
    bound: int,
    min_prime: int = 3,
) -> int:
    """
    Compute an exact upper bound `p_max` on the smallest prime factor of any
    non-trivial suffix `N_R > 1` that can complete `N_L = prefix_prod` to a
    quasiperfect number `N <= bound`.

    Uses exact `Fraction` arithmetic over:
      `I(N_L) * (p / (p - 1)) ^ k(p) > 2`,
    where `k(p) = max_remaining_prime_count(bound // prefix_prod, p)`.

    Returns 0 if no suffix `N_R > 1` can push abundancy strictly above 2
    (or if `prefix_prod` already exceeds `bound` / already overflows abundancy).
    """
    if prefix_prod < 1 or sigma_prefix < 1 or bound < prefix_prod:
        return 0
    budget = bound // prefix_prod
    if budget < min_prime * min_prime:
        return 0

    # If prefix already satisfies sigma(N_L) >= 2 * N_L, no proper extension
    # N_R > 1 can be quasiperfect (`abundancy_overflow_proper_extension_not_qpn`).
    if sigma_prefix >= 2 * prefix_prod:
        return 0

    base_abundancy = Fraction(sigma_prefix, prefix_prod)
    max_possible_p = math.isqrt(budget)
    if max_possible_p < min_prime:
        return 0

    def can_reach_two(p: int) -> bool:
        k = max_remaining_prime_count(budget, p)
        if k == 0:
            return False
        limit_factor = Fraction(p, p - 1) ** k
        return base_abundancy * limit_factor > 2

    if not can_reach_two(min_prime):
        return 0
    if can_reach_two(max_possible_p):
        return max_possible_p

    # `can_reach_two(p)` is monotone non-increasing in `p`, so binary search is exact.
    lo = min_prime
    hi = max_possible_p
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if can_reach_two(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def abundancy_limit_cutoff(
    prefix_prod: int,
    sigma_prefix: int,
    p: int,
) -> bool:
    """
    Return True if the exact limit bound `I(N_L) * (p / (p - 1)) <= 2` proves
    that no single prime power `p^(2e)` (for any `e >= 1`) can complete `N_L`
    to a quasiperfect number.
    """
    if p < 2 or prefix_prod < 1 or sigma_prefix < 1:
        raise ValueError("Invalid inputs to abundancy_limit_cutoff")
    return Fraction(sigma_prefix, prefix_prod) * Fraction(p, p - 1) <= 2


def max_exponent_for_prime(
    prefix_prod: int,
    sigma_prefix: int,
    p: int,
    bound: int,
) -> tuple[int, str]:
    """
    Compute the largest even-half exponent `e >= 0` worth exploring for prime `p`
    attached to `(prefix_prod, sigma_prefix)` under `N <= bound`, along with
    the exact cutoff reason (`"target_bound"` or `"abundancy_overflow"`).

    For `e = 1, 2, ...`:
    - If `prefix_prod * p^(2e) > bound`, stop with `"target_bound"`.
    - If `sigma(N_L) * sigma(p^(2e)) > 2 * N_L * p^(2e) + 1`, then `p^(2e)` and
      every higher exponent `p^(2e')` (`e' >= e`) strictly overflow abundancy
      by `abundancy_overflow_kill_sound`, so stop with `"abundancy_overflow"`.
    """
    if p < 2 or prefix_prod < 1 or sigma_prefix < 1:
        raise ValueError("Invalid inputs to max_exponent_for_prime")

    # Fast check: even with the limit p/(p-1), can abundancy ever overflow?
    limit_can_overflow = Fraction(sigma_prefix, prefix_prod) * Fraction(p, p - 1) > 2

    e = 0
    p_pow = 1
    p_sq = p * p
    s_pow = 1
    while True:
        next_p_pow = p_pow * p_sq
        if prefix_prod * next_p_pow > bound:
            return e, "target_bound"
        next_s_pow = s_pow * p_sq + p + 1
        if (
            limit_can_overflow
            and sigma_prefix * next_s_pow > 2 * prefix_prod * next_p_pow + 1
        ):
            return e, "abundancy_overflow"
        e += 1
        p_pow = next_p_pow
        s_pow = next_s_pow


@dataclass(frozen=True)
class LastPrimeSolution:
    """Result of solving `sigma(A) * sigma(p^(2e)) = 2 * A * p^(2e) + 1`."""

    prime: int
    half_exponent: int
    n_value: int
    sigma_value: int


def solve_last_prime_quadratic(
    prefix_prod: int,
    sigma_prefix: int,
    bound: int,
    *,
    excluded: frozenset[int] = frozenset(),
    exact_primes: frozenset[int] = frozenset(),
    prefix: str = "1",
) -> LastPrimeSolution | None:
    """
    Algebraically solve for a final prime factor `p^2` completing `A = prefix_prod`:

        sigma(A) * (p^2 + p + 1) = 2 * A * p^2 + 1
        <=> (2*A - S) * p^2 - S * p - (S - 1) = 0

    where `S = sigma_prefix`. Uses exact integer discriminant:

        Delta = S^2 + 4 * (2*A - S) * (S - 1).

    Returns a `LastPrimeSolution` if an admissible odd prime `p` exists with
    `A * p^2 <= bound`, else `None`.
    """
    a_coeff = 2 * prefix_prod - sigma_prefix
    if a_coeff <= 0:
        return None

    delta = sigma_prefix * sigma_prefix + 4 * a_coeff * (sigma_prefix - 1)
    if delta < 0:
        return None
    root = math.isqrt(delta)
    if root * root != delta:
        return None

    num = sigma_prefix + root
    den = 2 * a_coeff
    if num % den != 0:
        return None
    p = num // den

    if p < 3 or p % 2 == 0:
        return None
    if p in excluded or p in exact_primes or prefix_prod % p == 0:
        return None
    n_val = prefix_prod * p * p
    if n_val > bound:
        return None
    if not is_prime_deterministic(p, prefix=prefix):
        return None

    s_val = sigma_prefix * (p * p + p + 1)
    if s_val == 2 * n_val + 1:
        return LastPrimeSolution(
            prime=p,
            half_exponent=1,
            n_value=n_val,
            sigma_value=s_val,
        )
    return None


def solve_last_prime_tail(
    prefix_prod: int,
    sigma_prefix: int,
    bound: int,
    *,
    excluded: frozenset[int] = frozenset(),
    exact_primes: frozenset[int] = frozenset(),
    min_prime: int = 3,
    prefix: str = "1",
) -> list[LastPrimeSolution]:
    """
    Solve the entire single-prime-power tail `N = A * p^(2e) <= bound` (`e >= 1`).

    - For `e = 1`, solves algebraically via `solve_last_prime_quadratic`.
    - For `e >= 2`, applies the exact `p / (p - 1)` limit bound
      `p < 2*A / (2*A - S)` intersected with the exact 4th-root budget bound
      `p <= floor((bound // A)^(1/4))`, and checks every admissible odd prime
      and even exponent `2e` exactly.
    """
    solutions: list[LastPrimeSolution] = []

    sol_sq = solve_last_prime_quadratic(
        prefix_prod,
        sigma_prefix,
        bound,
        excluded=excluded,
        exact_primes=exact_primes,
        prefix=prefix,
    )
    if sol_sq is not None and sol_sq.prime >= min_prime:
        solutions.append(sol_sq)

    deficit = 2 * prefix_prod - sigma_prefix
    if deficit <= 0:
        return solutions

    budget = bound // prefix_prod
    if budget < min_prime**4:
        return solutions

    # Exact upper bound from I(A) * p/(p-1) > 2  <=>  p < 2*A / (2*A - S).
    limit_p_upper = (2 * prefix_prod - 1) // deficit
    # Exact upper bound from p^4 <= bound // A.
    budget_p_upper = math.isqrt(math.isqrt(budget))
    p_upper = min(limit_p_upper, budget_p_upper)
    if p_upper < min_prime:
        return solutions

    for p in sieve_odd_primes(p_upper):
        if p < min_prime or p in excluded or p in exact_primes:
            continue
        if prefix_prod % p == 0:
            continue
        if abundancy_limit_cutoff(prefix_prod, sigma_prefix, p):
            continue
        e = 2
        p_pow = p**4
        while prefix_prod * p_pow <= bound:
            s_val = sigma_prefix * sigma_prime_power(p, 2 * e)
            n_val = prefix_prod * p_pow
            if s_val == 2 * n_val + 1:
                solutions.append(
                    LastPrimeSolution(
                        prime=p,
                        half_exponent=e,
                        n_value=n_val,
                        sigma_value=s_val,
                    )
                )
            elif s_val > 2 * n_val + 1:
                break
            e += 1
            p_pow *= p * p

    return solutions


# ---------------------------------------------------------------------------
# Complete Reference Search Engine (with All Lean-Backed Kill Rules)
# ---------------------------------------------------------------------------


@dataclass
class SearchSummary:
    """Telemetry summary produced by `run_reference_search`."""

    bound: int
    nodes_visited: int = 0
    candidates_found: list[int] = field(default_factory=list)
    pruned_by_rule: dict[str, int] = field(default_factory=dict)

    def record_prune(self, rule: str) -> None:
        self.pruned_by_rule[rule] = self.pruned_by_rule.get(rule, 0) + 1


def _touchard_mod24_dead(sigma_prefix: int) -> bool:
    sm = sigma_prefix % 24
    return all((sm * r) % 24 not in (3, 19) for r in range(24))


def run_reference_search(
    bound: int,
    *,
    max_factor_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    max_nodes: int | None = None,
    factor_fn: Callable[..., dict[int, int]] = factor_integer_verified,
) -> SearchSummary:
    """
    Run the complete-by-construction pure-Python exact reference search for
    quasiperfect numbers `N <= bound`.

    Uses ONLY Lean-backed kill rules:
    - `target_bound`: `N_L > bound`
    - `abundancy_overflow`: `sigma(N_L) > 2 * N_L + 1` (or `>= 2 * N_L` for proper extensions)
    - `prefix_sigma_coprime`: `gcd(sigma(N_L), N_L) > 1`
    - `sieve_mod5`, `sieve_mod3`, `sieve_mod8` (using verified factorization of `sigma(p^(2e))`)
    - `touchard_mod24`: `sigma(N_L) * r mod 24 not in {3, 19}`
    - `abundancy_deficit_bound`: `bound_next_prime(...) < p_next` (no suffix `N_R > 1` can reach `I > 2`)
    - `last_prime_discriminant`: algebraic last-prime tail solver when only 1 prime can fit
    """
    if bound < 1:
        raise ValueError(f"Bound must be a positive integer, got {bound}")

    summary = SearchSummary(bound=bound)
    primes = sieve_odd_primes(math.isqrt(bound) + 1)
    sigma_bad_cache: dict[tuple[int, int], tuple[int, int | None]] = {}

    def get_sigma_and_bad_mod8(
        p: int, e: int, branch_prefix: str
    ) -> tuple[int, int | None]:
        key = (p, e)
        cached = sigma_bad_cache.get(key)
        if cached is not None:
            return cached
        s_pe = sigma_prime_power(p, 2 * e)
        q_bad = find_bad_mod8_prime_factor_verified(
            s_pe,
            max_steps=max_factor_steps,
            prefix=branch_prefix,
            factor_fn=factor_fn,
        )
        res = (s_pe, q_bad)
        sigma_bad_cache[key] = res
        return res

    # Iterative DFS stack entries:
    # (exact_vals, prefix_prod, sigma_prefix, excluded, next_idx)
    stack: list[tuple[tuple[tuple[int, int], ...], int, int, frozenset[int], int]] = [
        ((), 1, 1, frozenset(), 0)
    ]

    while stack:
        exact_vals, prefix_prod, sigma_prefix, excluded, next_idx = stack.pop()
        summary.nodes_visited += 1
        if max_nodes is not None and summary.nodes_visited > max_nodes:
            raise ResourceLimitError(
                "Reference search node budget exceeded",
                limit=max_nodes,
                prefix=format_branch_prefix(exact_vals),
            )

        if prefix_prod > bound:
            summary.record_prune("target_bound")
            continue

        # Direct check on the current prefix itself (N_R = 1).
        if sigma_prefix == 2 * prefix_prod + 1:
            summary.candidates_found.append(prefix_prod)

        # Prefix-sigma coprimality (`Bipartition.prefix_sigma_coprime`).
        if math.gcd(prefix_prod, sigma_prefix) > 1:
            summary.record_prune("prefix_sigma_coprime")
            continue

        # Abundancy overflow (`AbundancyBound.abundancy_overflow_kill_sound`
        # and `abundancy_overflow_proper_extension_not_qpn`).
        if sigma_prefix >= 2 * prefix_prod:
            summary.record_prune("abundancy_overflow")
            continue

        # Touchard mod-24 reachability.
        if _touchard_mod24_dead(sigma_prefix):
            summary.record_prune("touchard_mod24")
            continue

        budget = bound // prefix_prod
        z_max = math.isqrt(budget)

        # Find smallest undecided odd prime <= z_max.
        idx = next_idx
        exact_primes = frozenset(p for p, _ in exact_vals)
        while idx < len(primes) and primes[idx] <= z_max:
            cand = primes[idx]
            if cand not in exact_primes and cand not in excluded:
                break
            idx += 1

        if idx >= len(primes) or primes[idx] > z_max:
            summary.record_prune("target_bound")
            continue

        p_next = primes[idx]

        # Exact abundancy-deficit next-prime upper bound.
        p_max = bound_next_prime(prefix_prod, sigma_prefix, bound, p_next)
        if p_max < p_next:
            summary.record_prune("abundancy_deficit_bound")
            continue

        # If at most 1 remaining prime factor can fit (p_next^4 > budget),
        # solve the tail algebraically via the quadratic discriminant instead of enumerating.
        max_k = max_remaining_prime_count(budget, p_next)
        if max_k <= 1:
            tail_sols = solve_last_prime_tail(
                prefix_prod,
                sigma_prefix,
                bound,
                excluded=excluded,
                exact_primes=exact_primes,
                min_prime=p_next,
                prefix=format_branch_prefix(exact_vals),
            )
            for sol in tail_sols:
                summary.candidates_found.append(sol.n_value)
            summary.record_prune("last_prime_discriminant")
            continue

        # Branch 1: p_next does not divide N (`not_div`).
        stack.append(
            (exact_vals, prefix_prod, sigma_prefix, excluded | {p_next}, idx + 1)
        )

        # Branch 2: p_next^(2e) || N for every valid even exponent 2e up to exact cutoff.
        max_e, cutoff_reason = max_exponent_for_prime(
            prefix_prod, sigma_prefix, p_next, bound
        )
        summary.record_prune(cutoff_reason)

        div_by_3 = 3 in exact_primes or p_next == 3
        for e in range(1, max_e + 1):
            new_exact = exact_vals + ((p_next, e),)
            branch_prefix = format_branch_prefix(new_exact)
            s_pe, q_bad = get_sigma_and_bad_mod8(p_next, e, branch_prefix)
            if s_pe % 5 == 0:
                summary.record_prune("sieve_mod5")
                continue
            if div_by_3 and s_pe % 3 == 0:
                summary.record_prune("sieve_mod3")
                continue
            if q_bad is not None:
                summary.record_prune("sieve_mod8")
                continue
            stack.append(
                (
                    new_exact,
                    prefix_prod * (p_next ** (2 * e)),
                    sigma_prefix * s_pe,
                    excluded,
                    idx + 1,
                )
            )

    return summary


# ---------------------------------------------------------------------------
# Lean 4 Proof-Tree Certificate Emitter (Matching UALBF/Certificate/Schema.lean)
# ---------------------------------------------------------------------------


def _leaf_node(reason: dict[str, Any]) -> dict[str, Any]:
    return {"node": "leaf", "reason": reason}


def _bipartition_leaf_reason(
    z: int,
    prefix_prod: int,
    sigma_prefix: int,
    *,
    max_factor_steps: int,
    prefix: str,
) -> dict[str, Any]:
    z_sq = z * z
    two_n_plus_one = 2 * prefix_prod * z_sq + 1
    if two_n_plus_one % sigma_prefix != 0:
        return {"kind": "suffix_congruence"}
    if z == 1:
        s_total = sigma_prefix
    else:
        s_total = sigma_prefix * sigma_int_verified(
            z_sq, max_steps=max_factor_steps, prefix=prefix
        )
    if s_total % 24 not in (3, 19):
        return {"kind": "touchard_mod24"}
    if s_total == two_n_plus_one:
        raise ReferenceSearchError(
            f"Quasiperfect number candidate discovered at N={prefix_prod * z_sq}!"
        )
    return {"kind": "direct_check"}


def emit_proof_tree(
    bound: int,
    *,
    bipartition_threshold: int = DEFAULT_BIPARTITION_THRESHOLD,
    max_factor_steps: int = DEFAULT_MAX_FACTOR_STEPS,
    max_nodes: int | None = None,
    factor_fn: Callable[..., dict[int, int]] = factor_integer_verified,
) -> dict[str, Any]:
    """
    Emit a standalone Lean-4-verifiable proof-tree certificate (`CertFile`)
    certifying `forall N <= bound, not IsQuasiperfect N`.

    Constructed iteratively (no recursion limit issues even at `bound = 10^10`)
    using verified factorization of `sigma(p^(2e))` and strictly sound Lean
    leaf rules (`target_bound`, `sieve_mod8`, `sieve_mod3`, `sieve_mod5`,
    `touchard_mod24`, `prasad_sunitha`, `suffix_congruence`, `direct_check`).
    """
    if bound < 1:
        raise ValueError(f"Bound must be a positive integer, got {bound}")
    if bipartition_threshold < 1:
        raise ValueError(
            f"bipartition_threshold must be >= 1, got {bipartition_threshold}"
        )

    primes = sieve_odd_primes(math.isqrt(bound) + 1)
    sigma_bad_cache: dict[tuple[int, int], tuple[int, int | None]] = {}
    nodes_visited = 0

    def get_sigma_and_bad_mod8(
        p: int, e: int, branch_prefix: str
    ) -> tuple[int, int | None]:
        key = (p, e)
        cached = sigma_bad_cache.get(key)
        if cached is not None:
            return cached
        s_pe = sigma_prime_power(p, 2 * e)
        q_bad = find_bad_mod8_prime_factor_verified(
            s_pe,
            max_steps=max_factor_steps,
            prefix=branch_prefix,
            factor_fn=factor_fn,
        )
        res = (s_pe, q_bad)
        sigma_bad_cache[key] = res
        return res

    # Root placeholder to attach the constructed tree iteratively.
    root_holder: dict[str, Any] = {}
    excluded: set[int] = set()

    # Work stack entries are either:
    # - ("undo_excl", prime) to backtrack `excluded` in O(1), or
    # - ("node", parent_dict, slot, exact_vals, prefix_prod, sigma_prefix,
    #    higher_divs, next_idx, exclude_on_enter)
    work: list[tuple[Any, ...]] = [("node", root_holder, "tree", (), 1, 1, (), 0, None)]

    while work:
        frame = work.pop()
        if frame[0] == "undo_excl":
            excluded.discard(frame[1])
            continue

        (
            _,
            parent,
            slot,
            exact_vals,
            prefix_prod,
            sigma_prefix,
            higher_divs,
            next_idx,
            exclude_on_enter,
        ) = frame
        if exclude_on_enter is not None:
            excluded.add(exclude_on_enter)
            work.append(("undo_excl", exclude_on_enter))

        nodes_visited += 1
        if max_nodes is not None and nodes_visited > max_nodes:
            raise ResourceLimitError(
                "Proof-tree emission node budget exceeded",
                limit=max_nodes,
                prefix=format_branch_prefix(exact_vals),
            )

        # 1. Target-bound overflow (`UALBF.Engine.ruleA_safe`).
        forced_div = prefix_prod
        for hp, hk in higher_divs:
            forced_div *= hp**hk
            if forced_div > bound:
                break
        if forced_div > bound:
            parent[slot] = _leaf_node({"kind": "target_bound"})
            continue

        # 2. Modular sieve obstructions on assigned exact prime-power valuations.
        div_by_3 = any(p == 3 for p, _ in exact_vals) or any(
            p == 3 for p, _ in higher_divs
        )
        sieve_killed = False
        branch_prefix = format_branch_prefix(exact_vals)
        for p, e in exact_vals:
            two_e = 2 * e
            if (
                (p % 8 == 3 and two_e % 4 != 0)
                or (p % 8 == 5 and two_e % 8 not in (0, 6))
                or (p % 8 == 1 and two_e % 8 not in (0, 2))
            ):
                parent[slot] = _leaf_node({"kind": "mod8_exp_bound", "p": p, "e": e})
                sieve_killed = True
                break
            s_pe, q_bad = get_sigma_and_bad_mod8(p, e, branch_prefix)
            if s_pe % 5 == 0:
                parent[slot] = _leaf_node({"kind": "sieve_mod5", "p": p, "e": e})
                sieve_killed = True
                break
            if div_by_3 and s_pe % 3 == 0:
                parent[slot] = _leaf_node({"kind": "sieve_mod3", "p": p, "e": e})
                sieve_killed = True
                break
            if q_bad is not None:
                parent[slot] = _leaf_node(
                    {"kind": "sieve_mod8", "p": p, "e": e, "q": q_bad}
                )
                sieve_killed = True
                break
        if sieve_killed:
            continue

        # 3. Global Touchard mod-24 reachability (`reachability_soundness`).
        if _touchard_mod24_dead(sigma_prefix):
            parent[slot] = _leaf_node({"kind": "touchard_mod24"})
            continue

        z_max = math.isqrt(bound // prefix_prod)

        # 4. Prasad-Sunitha omega bound (`prasad_sunitha_component_bound_qpn`)
        #    when gcd(N, 15) = 1.
        if 3 in excluded and 5 in excluded:
            upper_idx = bisect_right(primes, z_max)
            # Primes with index < next_idx are already either in exact_vals or excluded.
            remaining_primes = max(0, upper_idx - next_idx)
            if len(exact_vals) + remaining_primes < PRASAD_SUNITHA_PROOF_BOUND:
                comp_set = {p for p, _ in exact_vals}
                for q in primes[next_idx:upper_idx]:
                    if q not in excluded:
                        comp_set.add(q)
                if len(comp_set) < PRASAD_SUNITHA_PROOF_BOUND:
                    parent[slot] = _leaf_node(
                        {
                            "kind": "prasad_sunitha",
                            "prime_limit": z_max,
                            "components": sorted(comp_set),
                        }
                    )
                    continue

        # 5. Resolve pending higher prime-power divisibility constraints `p^(2e) | N`.
        if higher_divs:
            hp, hk = higher_divs[0]
            e = hk // 2
            rest_higher = higher_divs[1:]
            node: dict[str, Any] = {
                "node": "split_prime_power",
                "p": hp,
                "e": e,
                "not_div": _leaf_node({"kind": "target_bound"}),
                "exact": None,
                "higher": None,
            }
            parent[slot] = node
            s_pe = sigma_prime_power(hp, 2 * e)
            work.append(
                (
                    "node",
                    node,
                    "higher",
                    exact_vals,
                    prefix_prod,
                    sigma_prefix,
                    ((hp, 2 * e + 2),) + rest_higher,
                    next_idx,
                    None,
                )
            )
            work.append(
                (
                    "node",
                    node,
                    "exact",
                    exact_vals + ((hp, e),),
                    prefix_prod * (hp ** (2 * e)),
                    sigma_prefix * s_pe,
                    rest_higher,
                    next_idx,
                    None,
                )
            )
            continue

        # 6. Split on small odd primes 3, 5 first (unlocks mod-3 sieve and
        #    Prasad-Sunitha), and keep splitting while `z_max > bipartition_threshold`.
        exact_set = {p for p, _ in exact_vals}
        split_prime: int | None = None
        new_next_idx = next_idx

        if 3 not in exact_set and 3 not in excluded:
            split_prime = 3
            if new_next_idx < len(primes) and primes[new_next_idx] == 3:
                new_next_idx += 1
        elif 3 in excluded and 5 not in exact_set and 5 not in excluded:
            split_prime = 5
            if new_next_idx < len(primes) and primes[new_next_idx] == 5:
                new_next_idx += 1
        elif z_max > bipartition_threshold:
            idx = next_idx
            while idx < len(primes) and primes[idx] <= z_max:
                cand = primes[idx]
                if cand not in exact_set and cand not in excluded:
                    split_prime = cand
                    new_next_idx = idx + 1
                    break
                idx += 1

        if split_prime is not None:
            node = {
                "node": "split_prime_power",
                "p": split_prime,
                "e": 1,
                "not_div": None,
                "exact": None,
                "higher": None,
            }
            parent[slot] = node
            s_p2 = sigma_prime_power(split_prime, 2)
            work.append(
                (
                    "node",
                    node,
                    "higher",
                    exact_vals,
                    prefix_prod,
                    sigma_prefix,
                    ((split_prime, 4),) + higher_divs,
                    new_next_idx,
                    None,
                )
            )
            work.append(
                (
                    "node",
                    node,
                    "exact",
                    exact_vals + ((split_prime, 1),),
                    prefix_prod * split_prime * split_prime,
                    sigma_prefix * s_p2,
                    higher_divs,
                    new_next_idx,
                    None,
                )
            )
            work.append(
                (
                    "node",
                    node,
                    "not_div",
                    exact_vals,
                    prefix_prod,
                    sigma_prefix,
                    higher_divs,
                    new_next_idx,
                    split_prime,
                )
            )
            continue

        # 7. Exhaustive coprime prefix-suffix bipartition.
        children: list[dict[str, Any]] = []
        for z in range(1, z_max + 1, 2):
            if any(z % p == 0 for p in exact_set) or any(z % p == 0 for p in excluded):
                continue
            reason = _bipartition_leaf_reason(
                z,
                prefix_prod,
                sigma_prefix,
                max_factor_steps=max_factor_steps,
                prefix=branch_prefix,
            )
            children.append({"z": z, "tree": _leaf_node(reason)})

        parent[slot] = {
            "node": "split_bipartition",
            "z_max": z_max,
            "children": children,
        }

    return {"bound": str(bound), "tree": root_holder["tree"]}


# ---------------------------------------------------------------------------
# Iterative JSON Serialization & Local Checker Mirror of Checker.lean
# ---------------------------------------------------------------------------


def _write_tree_json_iterative(tree: dict[str, Any], fp: TextIO) -> None:
    """Serialize a `CertTree` dict to JSON without recursion (handles depth > 10^4)."""
    # Stack items are either raw string tokens to emit or a `CertTree` dict to expand.
    stack: list[str | dict[str, Any]] = [tree]
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            fp.write(item)
            continue

        node_kind = item["node"]
        if node_kind == "leaf":
            fp.write(json.dumps(item, separators=(",", ":")))
        elif node_kind == "split_prime_power":
            p = int(item["p"])
            e = int(item["e"])
            stack.append("}")
            stack.append(item["higher"])
            stack.append(',"higher":')
            stack.append(item["exact"])
            stack.append(',"exact":')
            stack.append(item["not_div"])
            stack.append(f'{{"node":"split_prime_power","p":{p},"e":{e},"not_div":')
        elif node_kind == "split_bipartition":
            z_max = int(item["z_max"])
            children = item["children"]
            stack.append("]}")
            for idx in range(len(children) - 1, -1, -1):
                child = children[idx]
                z = int(child["z"])
                if idx < len(children) - 1:
                    stack.append(",")
                stack.append("}")
                stack.append(child["tree"])
                stack.append(f'{{"z":{z},"tree":')
            stack.append(f'{{"node":"split_bipartition","z_max":{z_max},"children":[')
        else:
            raise ValueError(f"Unknown proof-tree node kind: {node_kind!r}")


def write_proof_tree_json(cert: dict[str, Any], output_path: str | Path) -> Path:
    """Atomically write a `CertFile` dict as valid JSON using iterative serialization."""
    dest = Path(output_path)
    dest.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(
        prefix=f".{dest.name}.", suffix=".tmp", dir=str(dest.parent)
    )
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fp:
            bound_str = str(cert["bound"])
            fp.write(f'{{"bound":{json.dumps(bound_str)},"tree":')
            _write_tree_json_iterative(cert["tree"], fp)
            fp.write("}\n")
            fp.flush()
            os.fsync(fp.fileno())
        os.replace(tmp_path, dest)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink()
        raise
    return dest


def _format_verify_path(path_node: tuple[Any, ...] | None) -> str:
    """Iteratively reconstruct a diagnostic path string from linked frame tuples."""
    segments: list[str] = []
    cur = path_node
    while cur is not None:
        parent = cur[0]
        kind = cur[1]
        if kind == "split":
            _, _, p, e, branch = cur
            segments.append(f" -> splitPrimePower(p={p},e={e}).{branch}")
        elif kind == "bipart":
            _, _, z = cur
            segments.append(f"[z={z}]")
        elif kind == "min_prime":
            _, _, cp = cur
            segments.append(f"[p={cp}]")
        elif kind == "suffix":
            _, _, suffix = cur
            segments.append(str(suffix))
        else:
            raise ValueError(f"Unknown verify path segment kind: {kind!r}")
        cur = parent
    segments.reverse()
    return "root" + "".join(segments)


def verify_tree_locally(cert: dict[str, Any]) -> tuple[bool, str]:
    """
    Exact iterative Python mirror of `UALBF.Certificate.Checker.checkCert`.

    Used for offline self-verification and cross-checking when the compiled
    Lean 4 `validator` binary is not present. The authoritative verification
    remains `verify_cert.py --proof-tree` (Lean 4 `validator`).
    """
    if "bound" not in cert or "tree" not in cert:
        return False, "root: missing 'bound' or 'tree' field"
    try:
        bound = int(cert["bound"])
    except (TypeError, ValueError):
        return False, f"root: invalid bound {cert['bound']!r}"
    if bound < 0:
        return False, f"root: negative bound {bound}"

    def _next_odd(n: int) -> int:
        return n if n % 2 == 1 else n + 1

    def _advance_min_prime(
        cur_min: int,
        p: int,
        exact_primes: set[int],
        higher_primes: set[int],
    ) -> int:
        if p < cur_min:
            return cur_min
        for q in range(cur_min, p):
            if (
                q % 2 == 1
                and is_prime_deterministic(q)
                and q not in exact_primes
                and q not in higher_primes
                and q not in excluded
            ):
                return cur_min
        return p + 2

    def _odd_sq_prod(m: int, k: int) -> int:
        acc = 1
        for j in range(k):
            v = m + 2 * j
            acc *= v * v
        return acc

    def _odd_tail_ratio(m: int, k: int) -> tuple[int, int]:
        num, den = 1, 1
        for j in range(k):
            v = m + 2 * j
            num *= v
            den *= v - 1
        return num, den

    excluded: set[int] = set()
    # Stack items are either ("undo_excl", p) or
    # ("node", node, exact_vals, prefix_prod, sigma_prefix, higher_divs,
    #  min_prime, fixed_suffix, path_node, exclude_on_enter)
    stack: list[tuple[Any, ...]] = [
        ("node", cert["tree"], (), 1, 1, (), 3, None, None, None)
    ]

    while stack:
        frame = stack.pop()
        if frame[0] == "undo_excl":
            excluded.discard(frame[1])
            continue

        (
            _,
            node,
            exact_vals,
            prefix_prod,
            sigma_prefix,
            higher_divs,
            min_prime,
            fixed_suffix,
            path_node,
            exclude_on_enter,
        ) = frame
        if exclude_on_enter is not None:
            excluded.add(exclude_on_enter)
            stack.append(("undo_excl", exclude_on_enter))

        node_kind = node.get("node")
        if node_kind == "leaf":
            reason = node.get("reason", {})
            kind = reason.get("kind")
            if kind == "target_bound":
                fdiv = prefix_prod
                for hp, hk in higher_divs:
                    fdiv *= hp**hk
                if not (fdiv > bound):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: target_bound failed ({fdiv} <= {bound})",
                    )
            elif kind == "sieve_mod8":
                p = int(reason["p"])
                e = int(reason["e"])
                q = int(reason["q"])
                if not (
                    (p, e) in exact_vals
                    and is_prime_deterministic(q)
                    and q != 2
                    and q % 8 in (5, 7)
                    and sigma_prime_power(p, 2 * e) % q == 0
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: sieve_mod8(p={p}, e={e}, q={q}) invalid",
                    )
            elif kind == "sieve_mod3":
                p = int(reason["p"])
                e = int(reason["e"])
                div3 = any(ep == 3 for ep, _ in exact_vals) or any(
                    hp == 3 for hp, _ in higher_divs
                )
                if not (
                    (p, e) in exact_vals
                    and div3
                    and sigma_prime_power(p, 2 * e) % 3 == 0
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: sieve_mod3(p={p}, e={e}) invalid",
                    )
            elif kind == "sieve_mod5":
                p = int(reason["p"])
                e = int(reason["e"])
                if not ((p, e) in exact_vals and sigma_prime_power(p, 2 * e) % 5 == 0):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: sieve_mod5(p={p}, e={e}) invalid",
                    )
            elif kind == "touchard_mod24":
                if fixed_suffix is None:
                    if not _touchard_mod24_dead(sigma_prefix):
                        return (
                            False,
                            f"{_format_verify_path(path_node)}: touchard_mod24 failed",
                        )
                else:
                    s_total = (
                        sigma_prefix
                        if fixed_suffix == 1
                        else sigma_prefix
                        * sigma_int_verified(fixed_suffix * fixed_suffix)
                    )
                    if s_total % 24 in (3, 19):
                        return (
                            False,
                            f"{_format_verify_path(path_node)}: touchard_mod24 failed for z={fixed_suffix}",
                        )
            elif kind == "prasad_sunitha":
                prime_limit = int(reason["prime_limit"])
                components = [int(c) for c in reason["components"]]
                comp_set = set(components)
                if not (
                    3 in excluded
                    and 5 in excluded
                    and (prime_limit + 1) * (prime_limit + 1) > bound // prefix_prod
                    and len(components) < PRASAD_SUNITHA_PROOF_BOUND
                    and all(p in comp_set for p, _ in exact_vals)
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: prasad_sunitha preconditions failed",
                    )
                for q in sieve_odd_primes(prime_limit):
                    if q not in excluded and q not in comp_set:
                        return (
                            False,
                            f"{_format_verify_path(path_node)}: prasad_sunitha missing odd prime {q}",
                        )
            elif kind == "euler_ceiling":
                assigned = {p for p, _ in exact_vals} | {hp for hp, _ in higher_divs}
                prod_num = 1
                prod_den = 1
                for ap in assigned:
                    prod_num *= ap
                    prod_den *= ap - 1
                c_num, c_den = (20442, 10000) if 3 in excluded else (20522, 10000)
                if not (prod_num * c_den >= prod_den * c_num):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: euler_ceiling failed",
                    )
            elif kind == "coprime3_omega8":
                prime_limit = int(reason["prime_limit"])
                components = [int(c) for c in reason["components"]]
                comp_set = set(components)
                if not (
                    3 in excluded
                    and (prime_limit + 1) * (prime_limit + 1) > bound // prefix_prod
                    and len(components) < 8
                    and all(p in comp_set for p, _ in exact_vals)
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: coprime3_omega8 preconditions failed",
                    )
                for q in sieve_odd_primes(prime_limit):
                    if q not in excluded and q not in comp_set:
                        return (
                            False,
                            f"{_format_verify_path(path_node)}: coprime3_omega8 missing odd prime {q}",
                        )
            elif kind == "div3_omega7":
                prime_limit = int(reason["prime_limit"])
                components = [int(c) for c in reason["components"]]
                comp_set = set(components)
                div3 = any(ep == 3 for ep, _ in exact_vals) or any(
                    hp == 3 for hp, _ in higher_divs
                )
                if not (
                    div3
                    and (prime_limit + 1) * (prime_limit + 1) > bound // prefix_prod
                    and len(components) < 7
                    and all(p in comp_set for p, _ in exact_vals)
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: div3_omega7 preconditions failed",
                    )
                for q in sieve_odd_primes(prime_limit):
                    if q not in excluded and q not in comp_set:
                        return (
                            False,
                            f"{_format_verify_path(path_node)}: div3_omega7 missing odd prime {q}",
                        )
            elif kind == "mod8_exp_bound":
                p = int(reason["p"])
                e = int(reason["e"])
                two_e = 2 * e
                if not (
                    (p, e) in exact_vals
                    and (
                        (p % 8 == 3 and two_e % 4 != 0)
                        or (p % 8 == 5 and two_e % 8 not in (0, 6))
                        or (p % 8 == 1 and two_e % 8 not in (0, 2))
                    )
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: mod8_exp_bound(p={p}, e={e}) invalid",
                    )
            elif kind == "abundancy_overflow":
                if not (sigma_prefix >= 2 * prefix_prod + 2):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: abundancy_overflow failed",
                    )
            elif kind in ("abundancy_tail_bound", "abundancy_starvation"):
                qs = [int(q) for q in reason["qs"]]
                threshold = int(reason["threshold"])
                m = _next_odd(min_prime)
                fdiv = prefix_prod
                h_num, h_den = 1, 1
                for hp, hk in higher_divs:
                    fdiv *= hp**hk
                    h_num *= hp
                    h_den *= hp - 1
                allowed = (
                    set(qs)
                    | {ep for ep, _ in exact_vals}
                    | {hp for hp, _ in higher_divs}
                    | set(excluded)
                )
                qs_strict = all(
                    (m if idx == 0 else qs[idx - 1] + 1) <= q < threshold
                    for idx, q in enumerate(qs)
                )
                comp_ok = all(
                    (x in allowed) or (not is_prime_deterministic(x))
                    for x in range(m, threshold)
                )
                prod_sq = 1
                t_num, t_den = 1, 1
                for q in qs:
                    prod_sq *= q * q
                    t_num *= q
                    t_den *= q - 1
                if not (
                    m >= 3
                    and m <= threshold
                    and qs_strict
                    and comp_ok
                    and fdiv * prod_sq * (threshold * threshold) > bound
                    and sigma_prefix * h_num * t_num <= 2 * prefix_prod * h_den * t_den
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: {kind}(qs={qs}, threshold={threshold}) failed",
                    )
            elif kind == "single_prime_quadratic":
                m = _next_odd(min_prime)
                exact_primes_fs = frozenset(ep for ep, _ in exact_vals)
                if not (
                    not higher_divs
                    and m >= 3
                    and prefix_prod * (m**4) > bound
                    and sigma_prefix != 2 * prefix_prod + 1
                    and (
                        sigma_prefix >= 2 * prefix_prod
                        or solve_last_prime_quadratic(
                            prefix_prod,
                            sigma_prefix,
                            bound,
                            excluded=frozenset(excluded),
                            exact_primes=exact_primes_fs,
                        )
                        is None
                    )
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: single_prime_quadratic failed",
                    )
            elif kind in ("two_prime_terminal", "three_prime_terminal"):
                p_lo = int(reason["p_lo"])
                p_hi = int(reason["p_hi"])
                m = _next_odd(min_prime)
                exact_primes_fs = frozenset(ep for ep, _ in exact_vals)
                min_pow = 6 if kind == "two_prime_terminal" else 8
                abund_k = 2 if kind == "two_prime_terminal" else 3
                if not (
                    not higher_divs
                    and m >= 3
                    and prefix_prod * (m**min_pow) > bound
                    and sigma_prefix != 2 * prefix_prod + 1
                    and (
                        sigma_prefix >= 2 * prefix_prod
                        or solve_last_prime_quadratic(
                            prefix_prod,
                            sigma_prefix,
                            bound,
                            excluded=frozenset(excluded),
                            exact_primes=exact_primes_fs,
                        )
                        is None
                    )
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: {kind} preconditions failed",
                    )
                if p_lo > m:
                    lm = p_lo - 1
                    l_num = sigma_prefix * (lm * lm + lm + 1)
                    l_den = prefix_prod * (lm * lm)
                    p_min = prefix_prod * (m**4)
                    if not (
                        l_num > 2 * l_den and (l_num - 2 * l_den) * p_min > l_den
                    ):
                        return (
                            False,
                            f"{_format_verify_path(path_node)}: {kind} lower abundancy clamp failed",
                        )
                p_next = p_hi + 1
                if not (
                    prefix_prod * (p_next**4) > bound
                    or (
                        p_hi >= 1
                        and sigma_prefix * (p_next**abund_k)
                        <= 2 * prefix_prod * (p_hi**abund_k)
                    )
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: {kind} upper bound failed",
                    )
            elif kind == "suffix_congruence":
                if fixed_suffix is None:
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: suffix_congruence requires fixed suffix",
                    )
                if not (
                    sigma_prefix > 0
                    and (fixed_suffix * fixed_suffix * 2 * prefix_prod + 1)
                    % sigma_prefix
                    != 0
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: suffix_congruence failed for z={fixed_suffix}",
                    )
            elif kind == "direct_check":
                if fixed_suffix is None:
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: direct_check requires fixed suffix",
                    )
                n_val = prefix_prod * fixed_suffix * fixed_suffix
                s_val = (
                    sigma_prefix
                    if fixed_suffix == 1
                    else sigma_prefix * sigma_int_verified(fixed_suffix * fixed_suffix)
                )
                if s_val == 2 * n_val + 1:
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: direct_check failed for z={fixed_suffix}",
                    )
            else:
                return (
                    False,
                    f"{_format_verify_path(path_node)}: rejected unsound or unknown leaf '{kind}'",
                )
        elif node_kind == "split_prime_power":
            p = int(node["p"])
            e = int(node["e"])
            exact_primes = {ep for ep, _ in exact_vals}
            higher_primes = {hp for hp, _ in higher_divs}
            if not (
                is_prime_deterministic(p)
                and p % 2 == 1
                and e >= 1
                and p not in exact_primes
                and p not in excluded
            ):
                return (
                    False,
                    f"{_format_verify_path(path_node)}: invalid split_prime_power(p={p}, e={e})",
                )
            next_min = _advance_min_prime(min_prime, p, exact_primes, higher_primes)
            if e == 1:
                if any(hp == p for hp, _ in higher_divs):
                    return (
                        False,
                        f"{_format_verify_path(path_node)} -> splitPrimePower(p={p},e={e}): prime {p} already has higher constraint",
                    )
                next_higher = tuple((hp, hk) for hp, hk in higher_divs if hp != p) + (
                    (p, 4),
                )
                clean_higher = tuple((hp, hk) for hp, hk in higher_divs if hp != p)
                stack.append(
                    (
                        "node",
                        node["higher"],
                        exact_vals,
                        prefix_prod,
                        sigma_prefix,
                        next_higher,
                        next_min,
                        fixed_suffix,
                        (path_node, "split", p, e, "higher"),
                        None,
                    )
                )
                stack.append(
                    (
                        "node",
                        node["exact"],
                        exact_vals + ((p, 1),),
                        prefix_prod * p * p,
                        sigma_prefix * sigma_prime_power(p, 2),
                        clean_higher,
                        next_min,
                        None,
                        (path_node, "split", p, e, "exact"),
                        None,
                    )
                )
                stack.append(
                    (
                        "node",
                        node["not_div"],
                        exact_vals,
                        prefix_prod,
                        sigma_prefix,
                        higher_divs,
                        next_min,
                        fixed_suffix,
                        (path_node, "split", p, e, "not_div"),
                        p,
                    )
                )
            else:
                if (p, 2 * e) not in higher_divs:
                    return (
                        False,
                        f"{_format_verify_path(path_node)} -> splitPrimePower(p={p},e={e}): missing prior constraint {p}^{2 * e} | N",
                    )
                clean_higher = tuple((hp, hk) for hp, hk in higher_divs if hp != p)
                next_higher = clean_higher + ((p, 2 * e + 2),)
                stack.append(
                    (
                        "node",
                        node["higher"],
                        exact_vals,
                        prefix_prod,
                        sigma_prefix,
                        next_higher,
                        next_min,
                        fixed_suffix,
                        (path_node, "split", p, e, "higher"),
                        None,
                    )
                )
                stack.append(
                    (
                        "node",
                        node["exact"],
                        exact_vals + ((p, e),),
                        prefix_prod * (p ** (2 * e)),
                        sigma_prefix * sigma_prime_power(p, 2 * e),
                        clean_higher,
                        next_min,
                        None,
                        (path_node, "split", p, e, "exact"),
                        None,
                    )
                )
        elif node_kind == "split_min_prime":
            p_max = int(node["p_max"])
            m = _next_odd(min_prime)
            if higher_divs or prefix_prod <= 0 or m < 3:
                return (
                    False,
                    f"{_format_verify_path(path_node)}: invalid split_min_prime preconditions",
                )
            children = node["children"]
            present_ps = {int(ch["p"]) for ch in children}
            exact_primes = {ep for ep, _ in exact_vals}
            for q in range(m, p_max + 1, 2):
                if (
                    is_prime_deterministic(q)
                    and q not in exact_primes
                    and q not in excluded
                    and q not in present_ps
                ):
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: split_min_prime missing odd prime {q}",
                    )
            stack.append(
                (
                    "node",
                    node["tail"],
                    exact_vals,
                    prefix_prod,
                    sigma_prefix,
                    higher_divs,
                    max(min_prime, p_max + 1),
                    fixed_suffix,
                    (path_node, "suffix", ".tail"),
                    None,
                )
            )
            for ch in children:
                cp = int(ch["p"])
                stack.append(
                    (
                        "node",
                        ch["tree"],
                        exact_vals,
                        prefix_prod,
                        sigma_prefix,
                        ((cp, 2),),
                        max(min_prime, cp + 2),
                        fixed_suffix,
                        (path_node, "min_prime", cp),
                        None,
                    )
                )
            stack.append(
                (
                    "node",
                    node["no_more"],
                    exact_vals,
                    prefix_prod,
                    sigma_prefix,
                    higher_divs,
                    min_prime,
                    1,
                    (path_node, "suffix", ".no_more"),
                    None,
                )
            )
        elif node_kind == "split_bipartition":
            z_max = int(node["z_max"])
            if prefix_prod <= 0 or (z_max + 1) * (z_max + 1) <= bound // prefix_prod:
                return (
                    False,
                    f"{_format_verify_path(path_node)}: split_bipartition z_max={z_max} too small",
                )
            children = node["children"]
            present_zs = {int(ch["z"]) for ch in children}
            exact_primes = {ep for ep, _ in exact_vals}
            for z in range(1, z_max + 1, 2):
                if any(z % p == 0 for p in exact_primes) or any(
                    z % p == 0 for p in excluded
                ):
                    continue
                if z not in present_zs:
                    return (
                        False,
                        f"{_format_verify_path(path_node)}: missing required suffix child z={z}",
                    )
            for ch in children:
                z = int(ch["z"])
                stack.append(
                    (
                        "node",
                        ch["tree"],
                        exact_vals,
                        prefix_prod,
                        sigma_prefix,
                        higher_divs,
                        min_prime,
                        z,
                        (path_node, "bipart", z),
                        None,
                    )
                )
        else:
            return (
                False,
                f"{_format_verify_path(path_node)}: unknown node kind {node_kind!r}",
            )

    return True, f"Verified proof tree for N <= {bound}"


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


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
        help="Verify the emitted proof tree via verify_cert.py --proof-tree.",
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
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    try:
        bound = parse_bound(args.bound)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    try:
        if args.mode == "search":
            summary = run_reference_search(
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

        cert = emit_proof_tree(
            bound,
            bipartition_threshold=args.bipartition_threshold,
            max_factor_steps=args.max_factor_steps,
            max_nodes=args.max_nodes,
        )
        if args.output:
            out_path = write_proof_tree_json(cert, args.output)
            print(f"Wrote proof-tree certificate for N <= {bound} to {out_path}")
            if args.verify:
                verify_cert.verify_proof_tree_file(str(out_path))
        else:
            sys.stdout.write(f'{{"bound":{json.dumps(str(bound))},"tree":')
            _write_tree_json_iterative(cert["tree"], sys.stdout)
            sys.stdout.write("}\n")
        return 0
    except ReferenceSearchError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
