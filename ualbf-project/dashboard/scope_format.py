"""Unified human-readable scope formatting for the UALBF dashboard and trace logs."""

from __future__ import annotations


def format_sieve_limit_label(
    sieve_limit: int,
    effective_sieve_limit: int | None = None,
    *,
    comma_sep: bool = False,
) -> str:
    """Format the prime sieve cap, translating the 0 sentinel into dynamic wording."""
    if sieve_limit <= 0:
        if effective_sieve_limit is not None and effective_sieve_limit > 0:
            eff_str = (
                f"{effective_sieve_limit:,}"
                if comma_sep
                else str(effective_sieve_limit)
            )
            return f"dynamic (p < {eff_str})"
        return "dynamic"
    limit_str = f"{sieve_limit:,}" if comma_sep else str(sieve_limit)
    return f"p < {limit_str}"


def format_max_exponent_label(max_exponent: int) -> str:
    """Format the even-exponent cap, translating the 0 sentinel into dynamic wording."""
    if max_exponent <= 0:
        return "dynamic"
    return f"e <= {max_exponent}"


def format_scope_caps(
    sieve_limit: int,
    max_exponent: int,
    effective_sieve_limit: int | None = None,
    *,
    comma_sep: bool = False,
) -> str:
    """Format combined prime sieve and exponent caps without impossible zero inequalities."""
    sieve_label = format_sieve_limit_label(
        sieve_limit, effective_sieve_limit, comma_sep=comma_sep
    )
    exp_label = format_max_exponent_label(max_exponent)
    sieve_part = f"p: {sieve_label}" if sieve_limit <= 0 else sieve_label
    exp_part = f"e: {exp_label}" if max_exponent <= 0 else exp_label
    return f"{sieve_part}, {exp_part}"


def format_scope_notice(
    sieve_limit: int,
    max_exponent: int,
    exhaustive: bool,
    effective_sieve_limit: int | None = None,
) -> str:
    """Format the SearchScope log notice banner."""
    caps = format_scope_caps(sieve_limit, max_exponent, effective_sieve_limit)
    if exhaustive:
        return f"Search scope (exhaustive): {caps}."
    return (
        f"Search scope (non-exhaustive): {caps}. "
        "This run is NOT an exhaustive search of the target interval."
    )


def format_scope_summary(
    sieve_limit: int,
    max_exponent: int,
    exhaustive: bool,
    effective_sieve_limit: int | None = None,
) -> str:
    """Format the compact right-column Search Scope summary."""
    caps = format_scope_caps(sieve_limit, max_exponent, effective_sieve_limit)
    scope_kind = "exhaustive" if exhaustive else "non-exhaustive"
    return f"{caps} ({scope_kind})"


def format_done_status(
    target_min_log10: int | str,
    target_max_log10: int | str,
    elapsed_ms: int | str,
    sieve_limit: int,
    max_exponent: int,
    exhaustive: bool,
    effective_sieve_limit: int | None = None,
) -> str:
    """Format the Phase 4 completion status line."""
    if exhaustive:
        return (
            f"10^{target_min_log10} < N < 10^{target_max_log10} "
            f"Confirmed in {elapsed_ms}ms"
        )
    caps = format_scope_caps(sieve_limit, max_exponent, effective_sieve_limit)
    return (
        f"No QPN found in bounded scope 10^{target_min_log10} < N < 10^{target_max_log10} "
        f"({caps}) in {elapsed_ms}ms"
    )


def format_done_scope_status(
    target_min_log10: int | str,
    target_max_log10: int | str,
    exhaustive: bool,
) -> str:
    """Format the post-completion right-column Search Scope interval label."""
    scope_kind = "exhaustive" if exhaustive else "non-exhaustive"
    return f"10^{target_min_log10}..10^{target_max_log10} ({scope_kind})"


def format_panel_scope_line(
    sieve_limit: int,
    max_exponent: int,
    exhaustive: bool,
    effective_sieve_limit: int | None = None,
) -> str:
    """Format the bottom Scope line inside the main curses dashboard panel."""
    caps = format_scope_caps(sieve_limit, max_exponent, effective_sieve_limit)
    suffix = (
        "exhaustive" if exhaustive else "non-exhaustive — no lower bound established"
    )
    return f"Scope: {caps} ({suffix})"


def format_trace_sieve_config(
    sieve_limit: int,
    effective_sieve_limit: int | None = None,
) -> str:
    """Format the Prime sieve limit row in the trace log configuration box."""
    if sieve_limit <= 0:
        if effective_sieve_limit is not None and effective_sieve_limit > 0:
            return f"dynamic (p < {effective_sieve_limit:,})"
        return "dynamic (derived from target bound / prefix stop)"
    return f"{sieve_limit:,} (primes up to {sieve_limit:,} evaluated)"


def format_trace_exponent_config(max_exponent: int) -> str:
    """Format the Max even exponent row in the trace log configuration box."""
    if max_exponent <= 0:
        return "dynamic (unbounded; derived from target bound)"
    examples = ["p²", "p⁴", "p⁶", "p⁸"][: min(max_exponent, 4)]
    ellipsis = ", ..." if max_exponent > 4 else ""
    return f"{max_exponent} (test {', '.join(examples)}{ellipsis} for each prime p)"


def format_trace_phase1_loop(
    sieve_limit: int,
    max_exponent: int,
    effective_sieve_limit: int | None = None,
) -> str:
    """Format the Phase 1 loop description line in the trace log."""
    if sieve_limit <= 0:
        if effective_sieve_limit is not None and effective_sieve_limit > 0:
            prime_clause = f"odd prime p < {effective_sieve_limit:,} (dynamic)"
        else:
            prime_clause = "odd prime p (dynamic sieve limit)"
    else:
        prime_clause = f"odd prime p ≤ {sieve_limit:,}"

    if max_exponent <= 0:
        exp_clause = "even exponent 2e (dynamic)"
    else:
        exp_clause = f"even exponent 2e ∈ {{2..{2 * max_exponent}}}"

    return f"For each {prime_clause} and {exp_clause}:"
