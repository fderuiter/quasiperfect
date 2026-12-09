"""Exact iterative Python mirror of `UALBF.Certificate.Checker.checkCert`."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

from reference_search_lib.bounds import solve_last_prime_quadratic
from reference_search_lib.dfs import _touchard_mod24_dead
from reference_search_lib.factorization import (
    is_prime_deterministic,
    sieve_odd_primes,
    sigma_int_verified,
    sigma_prime_power,
)
from reference_search_lib.proof_tree import PRASAD_SUNITHA_PROOF_BOUND


@dataclass(slots=True)
class _VerifyState:
    """Transient verification context for the currently visited proof-tree node."""

    bound: int
    exact_vals: tuple[tuple[int, int], ...]
    prefix_prod: int
    sigma_prefix: int
    higher_divs: tuple[tuple[int, int], ...]
    min_prime: int
    fixed_suffix: int | None
    excluded: set[int]
    path_node: tuple[Any, ...] | None


_LeafChecker = Callable[[_VerifyState, dict[str, Any]], str | None]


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


def _next_odd(n: int) -> int:
    return n if n % 2 == 1 else n + 1


def _advance_min_prime(
    cur_min: int,
    p: int,
    exact_primes: set[int],
    higher_primes: set[int],
    excluded: set[int],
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


def _has_prime_3(state: _VerifyState) -> bool:
    return any(ep == 3 for ep, _ in state.exact_vals) or any(
        hp == 3 for hp, _ in state.higher_divs
    )


def _check_omega_component_bound(
    state: _VerifyState,
    reason: dict[str, Any],
    *,
    rule_name: str,
    min_omega: int,
    precondition_ok: bool,
) -> str | None:
    """Verify component-coverage preconditions for omega lower-bound leaf rules."""
    prime_limit = int(reason["prime_limit"])
    components = [int(c) for c in reason["components"]]
    comp_set = set(components)
    if not (
        precondition_ok
        and (prime_limit + 1) * (prime_limit + 1) > state.bound // state.prefix_prod
        and len(components) < min_omega
        and all(p in comp_set for p, _ in state.exact_vals)
    ):
        return (
            f"{_format_verify_path(state.path_node)}: {rule_name} preconditions failed"
        )
    for q in sieve_odd_primes(prime_limit):
        if q not in state.excluded and q not in comp_set:
            return (
                f"{_format_verify_path(state.path_node)}: "
                f"{rule_name} missing odd prime {q}"
            )
    return None


def _check_quadratic_tail_preconditions(
    state: _VerifyState,
    *,
    power_exp: int,
) -> bool:
    """Verify shared quadratic-tail preconditions for single/two-prime terminal leaves."""
    m = _next_odd(state.min_prime)
    exact_primes_fs = frozenset(ep for ep, _ in state.exact_vals)
    return (
        not state.higher_divs
        and m >= 3
        and state.prefix_prod * (m**power_exp) > state.bound
        and state.sigma_prefix != 2 * state.prefix_prod + 1
        and (
            state.sigma_prefix >= 2 * state.prefix_prod
            or solve_last_prime_quadratic(
                state.prefix_prod,
                state.sigma_prefix,
                state.bound,
                excluded=frozenset(state.excluded),
                exact_primes=exact_primes_fs,
            )
            is None
        )
    )


def _check_target_bound(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    del reason
    fdiv = state.prefix_prod
    for hp, hk in state.higher_divs:
        fdiv *= hp**hk
    if not (fdiv > state.bound):
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"target_bound failed ({fdiv} <= {state.bound})"
        )
    return None


def _check_sieve_mod8(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    p = int(reason["p"])
    e = int(reason["e"])
    q = int(reason["q"])
    if not (
        (p, e) in state.exact_vals
        and is_prime_deterministic(q)
        and q != 2
        and q % 8 in (5, 7)
        and sigma_prime_power(p, 2 * e) % q == 0
    ):
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"sieve_mod8(p={p}, e={e}, q={q}) invalid"
        )
    return None


def _check_sieve_mod3(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    p = int(reason["p"])
    e = int(reason["e"])
    if not (
        (p, e) in state.exact_vals
        and _has_prime_3(state)
        and sigma_prime_power(p, 2 * e) % 3 == 0
    ):
        return (
            f"{_format_verify_path(state.path_node)}: sieve_mod3(p={p}, e={e}) invalid"
        )
    return None


def _check_sieve_mod5(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    p = int(reason["p"])
    e = int(reason["e"])
    if not ((p, e) in state.exact_vals and sigma_prime_power(p, 2 * e) % 5 == 0):
        return (
            f"{_format_verify_path(state.path_node)}: sieve_mod5(p={p}, e={e}) invalid"
        )
    return None


def _check_touchard_mod24(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    del reason
    if state.fixed_suffix is None:
        if not _touchard_mod24_dead(state.sigma_prefix):
            return f"{_format_verify_path(state.path_node)}: touchard_mod24 failed"
        return None
    s_total = (
        state.sigma_prefix
        if state.fixed_suffix == 1
        else state.sigma_prefix
        * sigma_int_verified(state.fixed_suffix * state.fixed_suffix)
    )
    if s_total % 24 in (3, 19):
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"touchard_mod24 failed for z={state.fixed_suffix}"
        )
    return None


def _check_prasad_sunitha(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    return _check_omega_component_bound(
        state,
        reason,
        rule_name="prasad_sunitha",
        min_omega=PRASAD_SUNITHA_PROOF_BOUND,
        precondition_ok=3 in state.excluded and 5 in state.excluded,
    )


def _check_euler_ceiling(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    del reason
    assigned = {p for p, _ in state.exact_vals} | {hp for hp, _ in state.higher_divs}
    prod_num = 1
    prod_den = 1
    for ap in assigned:
        prod_num *= ap
        prod_den *= ap - 1
    c_num, c_den = (20442, 10000) if 3 in state.excluded else (20522, 10000)
    if not (prod_num * c_den >= prod_den * c_num):
        return f"{_format_verify_path(state.path_node)}: euler_ceiling failed"
    return None


def _check_coprime3_omega8(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    return _check_omega_component_bound(
        state,
        reason,
        rule_name="coprime3_omega8",
        min_omega=8,
        precondition_ok=3 in state.excluded,
    )


def _check_div3_omega7(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    return _check_omega_component_bound(
        state,
        reason,
        rule_name="div3_omega7",
        min_omega=7,
        precondition_ok=_has_prime_3(state),
    )


def _check_mod8_exp_bound(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    p = int(reason["p"])
    e = int(reason["e"])
    two_e = 2 * e
    if not (
        (p, e) in state.exact_vals
        and (
            (p % 8 == 3 and two_e % 4 != 0)
            or (p % 8 == 5 and two_e % 8 not in (0, 6))
            or (p % 8 == 1 and two_e % 8 not in (0, 2))
        )
    ):
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"mod8_exp_bound(p={p}, e={e}) invalid"
        )
    return None


def _check_abundancy_overflow(
    state: _VerifyState, reason: dict[str, Any]
) -> str | None:
    del reason
    if not (state.sigma_prefix >= 2 * state.prefix_prod + 2):
        return f"{_format_verify_path(state.path_node)}: abundancy_overflow failed"
    return None


def _check_abundancy_starvation_common(
    state: _VerifyState, reason: dict[str, Any], *, rule_name: str
) -> str | None:
    qs = [int(q) for q in reason["qs"]]
    threshold = int(reason["threshold"])
    m = _next_odd(state.min_prime)
    fdiv = state.prefix_prod
    h_num, h_den = 1, 1
    for hp, hk in state.higher_divs:
        fdiv *= hp**hk
        h_num *= hp
        h_den *= hp - 1
    allowed = (
        set(qs)
        | {ep for ep, _ in state.exact_vals}
        | {hp for hp, _ in state.higher_divs}
        | state.excluded
    )
    qs_strict = all(
        (m if idx == 0 else qs[idx - 1] + 1) <= q < threshold
        for idx, q in enumerate(qs)
    )
    comp_ok = all(
        (x in allowed) or (not is_prime_deterministic(x)) for x in range(m, threshold)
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
        and fdiv * prod_sq * (threshold * threshold) > state.bound
        and state.sigma_prefix * h_num * t_num <= 2 * state.prefix_prod * h_den * t_den
    ):
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"{rule_name}(qs={qs}, threshold={threshold}) failed"
        )
    return None


def _check_abundancy_starvation(
    state: _VerifyState, reason: dict[str, Any]
) -> str | None:
    return _check_abundancy_starvation_common(
        state, reason, rule_name="abundancy_starvation"
    )


def _check_abundancy_tail_bound(
    state: _VerifyState, reason: dict[str, Any]
) -> str | None:
    return _check_abundancy_starvation_common(
        state, reason, rule_name="abundancy_tail_bound"
    )


def _check_single_prime_quadratic(
    state: _VerifyState, reason: dict[str, Any]
) -> str | None:
    del reason
    if not _check_quadratic_tail_preconditions(state, power_exp=4):
        return f"{_format_verify_path(state.path_node)}: single_prime_quadratic failed"
    return None


def _check_multi_prime_terminal(
    state: _VerifyState,
    reason: dict[str, Any],
    *,
    rule_name: str,
    min_pow: int,
    abund_k: int,
) -> str | None:
    p_lo = int(reason["p_lo"])
    p_hi = int(reason["p_hi"])
    m = _next_odd(state.min_prime)
    if not _check_quadratic_tail_preconditions(state, power_exp=min_pow):
        return (
            f"{_format_verify_path(state.path_node)}: {rule_name} preconditions failed"
        )
    if p_lo > m:
        lm = p_lo - 1
        l_num = state.sigma_prefix * (lm * lm + lm + 1)
        l_den = state.prefix_prod * (lm * lm)
        p_min = state.prefix_prod * (m**4)
        if not (l_num > 2 * l_den and (l_num - 2 * l_den) * p_min > l_den):
            return (
                f"{_format_verify_path(state.path_node)}: "
                f"{rule_name} lower abundancy clamp failed"
            )
    p_next = p_hi + 1
    if not (
        state.prefix_prod * (p_next**4) > state.bound
        or (
            p_hi >= 1
            and state.sigma_prefix * (p_next**abund_k)
            <= 2 * state.prefix_prod * (p_hi**abund_k)
        )
    ):
        return f"{_format_verify_path(state.path_node)}: {rule_name} upper bound failed"
    return None


def _check_two_prime_terminal(
    state: _VerifyState, reason: dict[str, Any]
) -> str | None:
    return _check_multi_prime_terminal(
        state,
        reason,
        rule_name="two_prime_terminal",
        min_pow=6,
        abund_k=2,
    )


def _check_three_prime_terminal(
    state: _VerifyState, reason: dict[str, Any]
) -> str | None:
    return _check_multi_prime_terminal(
        state,
        reason,
        rule_name="three_prime_terminal",
        min_pow=8,
        abund_k=3,
    )


def _check_suffix_congruence(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    del reason
    if state.fixed_suffix is None:
        return (
            f"{_format_verify_path(state.path_node)}: "
            "suffix_congruence requires fixed suffix"
        )
    if not (
        state.sigma_prefix > 0
        and (state.fixed_suffix * state.fixed_suffix * 2 * state.prefix_prod + 1)
        % state.sigma_prefix
        != 0
    ):
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"suffix_congruence failed for z={state.fixed_suffix}"
        )
    return None


def _check_direct_check(state: _VerifyState, reason: dict[str, Any]) -> str | None:
    del reason
    if state.fixed_suffix is None:
        return (
            f"{_format_verify_path(state.path_node)}: "
            "direct_check requires fixed suffix"
        )
    n_val = state.prefix_prod * state.fixed_suffix * state.fixed_suffix
    s_val = (
        state.sigma_prefix
        if state.fixed_suffix == 1
        else state.sigma_prefix
        * sigma_int_verified(state.fixed_suffix * state.fixed_suffix)
    )
    if s_val == 2 * n_val + 1:
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"direct_check failed for z={state.fixed_suffix}"
        )
    return None


_LEAF_RULE_CHECKERS: dict[str, _LeafChecker] = {
    "target_bound": _check_target_bound,
    "sieve_mod8": _check_sieve_mod8,
    "sieve_mod3": _check_sieve_mod3,
    "sieve_mod5": _check_sieve_mod5,
    "touchard_mod24": _check_touchard_mod24,
    "prasad_sunitha": _check_prasad_sunitha,
    "euler_ceiling": _check_euler_ceiling,
    "coprime3_omega8": _check_coprime3_omega8,
    "div3_omega7": _check_div3_omega7,
    "mod8_exp_bound": _check_mod8_exp_bound,
    "abundancy_overflow": _check_abundancy_overflow,
    "abundancy_starvation": _check_abundancy_starvation,
    "abundancy_tail_bound": _check_abundancy_tail_bound,
    "single_prime_quadratic": _check_single_prime_quadratic,
    "two_prime_terminal": _check_two_prime_terminal,
    "three_prime_terminal": _check_three_prime_terminal,
    "suffix_congruence": _check_suffix_congruence,
    "direct_check": _check_direct_check,
}


def _enqueue_split_prime_power_frames(
    stack: list[tuple[Any, ...]],
    node: dict[str, Any],
    state: _VerifyState,
    *,
    p: int,
    e: int,
    clean_higher: tuple[tuple[int, int], ...],
    next_min: int,
    include_not_div: bool,
) -> None:
    """Push `higher`, `exact`, and optional `not_div` verification frames."""
    next_higher = clean_higher + ((p, 2 * e + 2),)
    stack.append(
        (
            "node",
            node["higher"],
            state.exact_vals,
            state.prefix_prod,
            state.sigma_prefix,
            next_higher,
            next_min,
            state.fixed_suffix,
            (state.path_node, "split", p, e, "higher"),
            None,
        )
    )
    stack.append(
        (
            "node",
            node["exact"],
            state.exact_vals + ((p, e),),
            state.prefix_prod * (p ** (2 * e)),
            state.sigma_prefix * sigma_prime_power(p, 2 * e),
            clean_higher,
            next_min,
            None,
            (state.path_node, "split", p, e, "exact"),
            None,
        )
    )
    if include_not_div:
        stack.append(
            (
                "node",
                node["not_div"],
                state.exact_vals,
                state.prefix_prod,
                state.sigma_prefix,
                state.higher_divs,
                next_min,
                state.fixed_suffix,
                (state.path_node, "split", p, e, "not_div"),
                p,
            )
        )


def _handle_split_prime_power(
    node: dict[str, Any],
    state: _VerifyState,
    stack: list[tuple[Any, ...]],
) -> str | None:
    p = int(node["p"])
    e = int(node["e"])
    exact_primes = {ep for ep, _ in state.exact_vals}
    higher_primes = {hp for hp, _ in state.higher_divs}
    if not (
        is_prime_deterministic(p)
        and p % 2 == 1
        and e >= 1
        and p not in exact_primes
        and p not in state.excluded
    ):
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"invalid split_prime_power(p={p}, e={e})"
        )
    next_min = _advance_min_prime(
        state.min_prime, p, exact_primes, higher_primes, state.excluded
    )
    if e == 1:
        if any(hp == p for hp, _ in state.higher_divs):
            return (
                f"{_format_verify_path(state.path_node)} -> splitPrimePower(p={p},e={e}): "
                f"prime {p} already has higher constraint"
            )
    elif (p, 2 * e) not in state.higher_divs:
        return (
            f"{_format_verify_path(state.path_node)} -> splitPrimePower(p={p},e={e}): "
            f"missing prior constraint {p}^{2 * e} | N"
        )
    clean_higher = tuple((hp, hk) for hp, hk in state.higher_divs if hp != p)
    _enqueue_split_prime_power_frames(
        stack,
        node,
        state,
        p=p,
        e=e,
        clean_higher=clean_higher,
        next_min=next_min,
        include_not_div=(e == 1),
    )
    return None


def _handle_split_min_prime(
    node: dict[str, Any],
    state: _VerifyState,
    stack: list[tuple[Any, ...]],
) -> str | None:
    p_max = int(node["p_max"])
    m = _next_odd(state.min_prime)
    if state.higher_divs or state.prefix_prod <= 0 or m < 3:
        return (
            f"{_format_verify_path(state.path_node)}: "
            "invalid split_min_prime preconditions"
        )
    children = node["children"]
    present_ps = {int(ch["p"]) for ch in children}
    exact_primes = {ep for ep, _ in state.exact_vals}
    for q in range(m, p_max + 1, 2):
        if (
            is_prime_deterministic(q)
            and q not in exact_primes
            and q not in state.excluded
            and q not in present_ps
        ):
            return (
                f"{_format_verify_path(state.path_node)}: "
                f"split_min_prime missing odd prime {q}"
            )
    stack.append(
        (
            "node",
            node["tail"],
            state.exact_vals,
            state.prefix_prod,
            state.sigma_prefix,
            state.higher_divs,
            max(state.min_prime, p_max + 1),
            state.fixed_suffix,
            (state.path_node, "suffix", ".tail"),
            None,
        )
    )
    for ch in children:
        cp = int(ch["p"])
        stack.append(
            (
                "node",
                ch["tree"],
                state.exact_vals,
                state.prefix_prod,
                state.sigma_prefix,
                ((cp, 2),),
                max(state.min_prime, cp + 2),
                state.fixed_suffix,
                (state.path_node, "min_prime", cp),
                None,
            )
        )
    stack.append(
        (
            "node",
            node["no_more"],
            state.exact_vals,
            state.prefix_prod,
            state.sigma_prefix,
            state.higher_divs,
            state.min_prime,
            1,
            (state.path_node, "suffix", ".no_more"),
            None,
        )
    )
    return None


def _handle_split_bipartition(
    node: dict[str, Any],
    state: _VerifyState,
    stack: list[tuple[Any, ...]],
) -> str | None:
    z_max = int(node["z_max"])
    if (
        state.prefix_prod <= 0
        or (z_max + 1) * (z_max + 1) <= state.bound // state.prefix_prod
    ):
        return (
            f"{_format_verify_path(state.path_node)}: "
            f"split_bipartition z_max={z_max} too small"
        )
    children = node["children"]
    present_zs = {int(ch["z"]) for ch in children}
    exact_primes = {ep for ep, _ in state.exact_vals}
    for z in range(1, z_max + 1, 2):
        if any(z % p == 0 for p in exact_primes) or any(
            z % p == 0 for p in state.excluded
        ):
            continue
        if z not in present_zs:
            return (
                f"{_format_verify_path(state.path_node)}: "
                f"missing required suffix child z={z}"
            )
    for ch in children:
        z = int(ch["z"])
        stack.append(
            (
                "node",
                ch["tree"],
                state.exact_vals,
                state.prefix_prod,
                state.sigma_prefix,
                state.higher_divs,
                state.min_prime,
                z,
                (state.path_node, "bipart", z),
                None,
            )
        )
    return None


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

        state = _VerifyState(
            bound=bound,
            exact_vals=exact_vals,
            prefix_prod=prefix_prod,
            sigma_prefix=sigma_prefix,
            higher_divs=higher_divs,
            min_prime=min_prime,
            fixed_suffix=fixed_suffix,
            excluded=excluded,
            path_node=path_node,
        )

        node_kind = node.get("node")
        if node_kind == "leaf":
            reason = node.get("reason", {})
            kind = reason.get("kind")
            checker = _LEAF_RULE_CHECKERS.get(kind) if isinstance(kind, str) else None
            if checker is None:
                return (
                    False,
                    f"{_format_verify_path(path_node)}: rejected unsound or unknown leaf '{kind}'",
                )
            err = checker(state, reason)
        elif node_kind == "split_prime_power":
            err = _handle_split_prime_power(node, state, stack)
        elif node_kind == "split_min_prime":
            err = _handle_split_min_prime(node, state, stack)
        elif node_kind == "split_bipartition":
            err = _handle_split_bipartition(node, state, stack)
        else:
            err = f"{_format_verify_path(path_node)}: unknown node kind {node_kind!r}"

        if err is not None:
            return False, err

    return True, f"Verified proof tree for N <= {bound}"
