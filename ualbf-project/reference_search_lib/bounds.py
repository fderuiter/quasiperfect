"""Exact int / Fraction abundancy, exponent cutoff, and last-prime primitives."""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction

from reference_search_lib.factorization import (
    is_prime_deterministic,
    sieve_odd_primes,
    sigma_prime_power,
)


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
