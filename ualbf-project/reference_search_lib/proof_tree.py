"""Lean 4 proof-tree certificate emission and iterative JSON serialization."""

from __future__ import annotations

import errno
import json
import math
import os
import tempfile
from bisect import bisect_right
from collections.abc import Callable
from pathlib import Path
from typing import Any, TextIO

from reference_search_lib.dfs import _touchard_mod24_dead
from reference_search_lib.factorization import (
    DEFAULT_MAX_FACTOR_STEPS,
    ReferenceSearchError,
    ResourceLimitError,
    factor_integer_verified,
    format_branch_prefix,
    make_sigma_and_bad_mod8_cache,
    sieve_odd_primes,
    sigma_int_verified,
    sigma_prime_power,
)

# Prasad-Sunitha proven lower bound on omega(N) when gcd(N, 15) = 1
# (matching `UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND`).
PRASAD_SUNITHA_PROOF_BOUND: int = 15

# Default suffix threshold matching `ualbf-project/rust-engine/src/dfs_tree.rs`.
DEFAULT_BIPARTITION_THRESHOLD: int = 64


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


def _enqueue_prime_power_frames(
    work: list[tuple[Any, ...]],
    node: dict[str, Any],
    p: int,
    e: int,
    exact_vals: tuple[tuple[int, int], ...],
    prefix_prod: int,
    sigma_prefix: int,
    remaining_higher: tuple[tuple[int, int], ...],
    next_idx: int,
    *,
    include_not_div: bool = False,
) -> None:
    """Push `higher`, `exact`, and optional `not_div` frames for a prime-power split."""
    s_pe = sigma_prime_power(p, 2 * e)
    work.append(
        (
            "node",
            node,
            "higher",
            exact_vals,
            prefix_prod,
            sigma_prefix,
            ((p, 2 * e + 2),) + remaining_higher,
            next_idx,
            None,
        )
    )
    work.append(
        (
            "node",
            node,
            "exact",
            exact_vals + ((p, e),),
            prefix_prod * (p ** (2 * e)),
            sigma_prefix * s_pe,
            remaining_higher,
            next_idx,
            None,
        )
    )
    if include_not_div:
        work.append(
            (
                "node",
                node,
                "not_div",
                exact_vals,
                prefix_prod,
                sigma_prefix,
                remaining_higher,
                next_idx,
                p,
            )
        )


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
    get_sigma_and_bad_mod8 = make_sigma_and_bad_mod8_cache(
        max_factor_steps=max_factor_steps,
        factor_fn=factor_fn,
    )
    nodes_visited = 0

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

        # 1. Target-bound overflow (`UALBF.Certificate.Soundness.checkLeaf_targetBound_sound`).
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
            _enqueue_prime_power_frames(
                work,
                node,
                hp,
                e,
                exact_vals,
                prefix_prod,
                sigma_prefix,
                rest_higher,
                next_idx,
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
            _enqueue_prime_power_frames(
                work,
                node,
                split_prime,
                1,
                exact_vals,
                prefix_prod,
                sigma_prefix,
                higher_divs,
                new_next_idx,
                include_not_div=True,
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
    if dest.is_dir():
        raise IsADirectoryError(errno.EISDIR, "Is a directory", str(dest))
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
