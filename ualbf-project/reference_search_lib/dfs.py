"""Complete-by-construction pure-Python exact DFS reference search engine."""

from __future__ import annotations

import math
from collections.abc import Callable
from dataclasses import dataclass, field

from reference_search_lib.bounds import (
    bound_next_prime,
    max_exponent_for_prime,
    max_remaining_prime_count,
    solve_last_prime_tail,
)
from reference_search_lib.factorization import (
    DEFAULT_MAX_FACTOR_STEPS,
    ResourceLimitError,
    factor_integer_verified,
    format_branch_prefix,
    make_sigma_and_bad_mod8_cache,
    sieve_odd_primes,
)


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
    get_sigma_and_bad_mod8 = make_sigma_and_bad_mod8_cache(
        max_factor_steps=max_factor_steps,
        factor_fn=factor_fn,
    )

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
