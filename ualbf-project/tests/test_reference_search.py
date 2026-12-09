"""
Unit, end-to-end, fail-closed, and cross-check tests for `reference_search.py`.
"""

from __future__ import annotations

import json
import math
import os
import re
import subprocess
import sys
import tomllib
import tracemalloc
from fractions import Fraction
from pathlib import Path

import pytest

import cli_util
import reference_search as rs
from verify_cert import find_lean_validator, verify_proof_tree_file

PROJECT_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = PROJECT_ROOT.parent


def _find_rust_engine_binary() -> Path | None:
    candidates = [
        PROJECT_ROOT / "target" / "release" / "ualbf_engine",
        PROJECT_ROOT / "rust-engine" / "target" / "release" / "ualbf_engine",
        REPO_ROOT / "target" / "release" / "ualbf_engine",
    ]
    cargo_target = os.environ.get("CARGO_TARGET_DIR")
    if cargo_target:
        candidates.insert(0, Path(cargo_target) / "release" / "ualbf_engine")
    for cand in candidates:
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand
    return None


class TestExactPrimalityAndFactorization:
    @pytest.mark.parametrize("p", [2, 3, 5, 7, 13, 31, 127, 10007, 1_000_000_007])
    def test_deterministic_primality_accepts_primes(self, p: int) -> None:
        assert rs.is_prime_deterministic(p) is True

    @pytest.mark.parametrize(
        "n", [0, 1, 4, 9, 15, 25, 561, 1105, 1729, 41041, 10007 * 10009]
    )
    def test_deterministic_primality_rejects_non_primes(self, n: int) -> None:
        assert rs.is_prime_deterministic(n) is False

    def test_deterministic_primality_fails_closed_above_proven_limit(self) -> None:
        huge = rs.DETERMINISTIC_PRIMALITY_LIMIT + 2
        while any(huge % p == 0 for p in rs._DETERMINISTIC_MR_BASES):
            huge += 2
        with pytest.raises(rs.FactorizationError, match="branch_prefix=3\\^2"):
            rs.is_prime_deterministic(huge, prefix="3^2")

    def test_factor_integer_verified_trial_and_pollard_rho(self) -> None:
        assert rs.factor_integer_verified(1) == {}
        assert rs.factor_integer_verified(360) == {2: 3, 3: 2, 5: 1}
        # Semiprime with both factors > 10_000 exercises Brent's Pollard rho.
        semiprime = 10007 * 10009
        assert rs.factor_integer_verified(semiprime) == {10007: 1, 10009: 1}

    def test_factor_integer_verified_fail_closed_on_step_limit(self) -> None:
        semiprime = 10007 * 10009
        with pytest.raises(rs.FactorizationError) as exc_info:
            rs.factor_integer_verified(
                semiprime,
                max_steps=5,
                trial_limit=10,
                prefix="3^2 * 5^2",
            )
        err = str(exc_info.value)
        assert str(semiprime) in err
        assert "3^2 * 5^2" in err

    def test_factor_integer_verified_invalid_inputs(self) -> None:
        with pytest.raises(ValueError):
            rs.factor_integer_verified(0)
        with pytest.raises(rs.FactorizationError):
            rs.factor_integer_verified(15, max_steps=0, prefix="3^2")

    def test_sigma_prime_power_and_sigma_int_verified(self) -> None:
        assert rs.sigma_prime_power(3, 2) == 13
        assert rs.sigma_prime_power(5, 2) == 31
        assert rs.sigma_int_verified(1) == 1
        assert rs.sigma_int_verified(225) == 13 * 31
        with pytest.raises(ValueError):
            rs.sigma_prime_power(1, 2)
        with pytest.raises(ValueError):
            rs.sigma_int_verified(0)


class TestAbundancyDeficitAndExponentCutoff:
    def test_max_remaining_prime_count_exact_powers(self) -> None:
        assert rs.max_remaining_prime_count(0, 3) == 0
        assert rs.max_remaining_prime_count(8, 3) == 0
        assert rs.max_remaining_prime_count(9, 3) == 1
        assert rs.max_remaining_prime_count(80, 3) == 1
        assert rs.max_remaining_prime_count(81, 3) == 2
        assert rs.max_remaining_prime_count(729, 3) == 3

    def test_bound_next_prime_exact_fraction_monotonicity(self) -> None:
        # Prefix N_L = 3^2 = 9, sigma(9) = 13, bound = 10^8.
        p_max = rs.bound_next_prime(9, 13, 10**8, min_prime=5)
        assert p_max >= 5
        budget = (10**8) // 9
        base = Fraction(13, 9)
        # At p_max, abundancy limit strictly exceeds 2.
        k_at = rs.max_remaining_prime_count(budget, p_max)
        assert base * (Fraction(p_max, p_max - 1) ** k_at) > 2
        # At p_max + 1, abundancy limit does not exceed 2.
        k_next = rs.max_remaining_prime_count(budget, p_max + 1)
        assert base * (Fraction(p_max + 1, p_max) ** k_next) <= 2

    def test_bound_next_prime_returns_zero_when_unfillable_or_overflowing(self) -> None:
        # Prefix N_L = 1, sigma(1) = 1, bound = 100: even 3^2 gives at most 2 primes,
        # (3/2)^2 = 9/4 > 2 so p_max = 3; with min_prime=5, (5/4)^1 <= 2 -> 0.
        assert rs.bound_next_prime(1, 1, 100, min_prime=5) == 0
        # Already overflowing prefix (sigma >= 2 * N_L) returns 0.
        assert rs.bound_next_prime(10, 21, 10**12, min_prime=3) == 0
        # Budget smaller than min_prime^2 returns 0.
        assert rs.bound_next_prime(100, 150, 500, min_prime=3) == 0

    def test_abundancy_limit_cutoff_p_over_p_minus_1(self) -> None:
        # I(9) = 13/9:
        #   with p = 3: (13/9) * (3/2) = 39/18 > 2 -> False (not cut off)
        #   with p = 5: (13/9) * (5/4) = 65/36 <= 2 -> True (cut off!)
        assert rs.abundancy_limit_cutoff(9, 13, 3) is False
        assert rs.abundancy_limit_cutoff(9, 13, 5) is True
        with pytest.raises(ValueError):
            rs.abundancy_limit_cutoff(9, 13, 1)

    def test_max_exponent_for_prime_target_bound_and_abundancy_overflow(self) -> None:
        # Target-bound cutoff for prefix 1, p = 3, bound = 1000:
        # 3^2 = 9, 3^4 = 81, 3^6 = 729 <= 1000; 3^8 = 6561 > 1000 -> e = 3.
        max_e, reason = rs.max_exponent_for_prime(1, 1, 3, 1000)
        assert max_e == 3
        assert reason == "target_bound"

        # Abundancy-overflow cutoff: prefix with I(N_L) = 19/10 and p = 3.
        # e = 1: (19/10) * (13/9) = 247/90 > 2 + 1/90 -> immediate overflow at e = 1!
        max_e_ov, reason_ov = rs.max_exponent_for_prime(10, 19, 3, 10**12)
        assert max_e_ov == 0
        assert reason_ov == "abundancy_overflow"

        # Prefix with I(N_L) = 161/100 = 1.61 and p = 5:
        # limit (161/100)*(5/4) = 805/400 > 2;
        # e = 1: 161 * 31 = 4991 <= 2 * (100 * 25) + 1 = 5001 (allowed),
        # e = 2: 161 * 781 = 125741 > 2 * (100 * 625) + 1 = 125001 (overflow!).
        max_e_two, reason_two = rs.max_exponent_for_prime(100, 161, 5, 10**12)
        assert max_e_two == 1
        assert reason_two == "abundancy_overflow"


class TestLastPrimeDiscriminantSolver:
    def test_quadratic_discriminant_rejects_non_square(self) -> None:
        # A = 9, S = 13 -> Delta = 13^2 + 4*(18 - 13)*(13 - 1) = 409 (not a square).
        assert rs.solve_last_prime_quadratic(9, 13, 10**12) is None

    def test_quadratic_discriminant_finds_exact_algebraic_solution(self) -> None:
        # Synthetic prefix A = 25, S = 43:
        # 43 * (7^2 + 7 + 1) = 43 * 57 = 2451 = 2 * (25 * 49) + 1.
        sol = rs.solve_last_prime_quadratic(25, 43, 10**6)
        assert sol is not None
        assert sol.prime == 7
        assert sol.half_exponent == 1
        assert sol.n_value == 25 * 49
        assert sol.sigma_value == 2451

        # Respects excluded primes and target bound.
        assert (
            rs.solve_last_prime_quadratic(25, 43, 10**6, excluded=frozenset({7}))
            is None
        )
        assert rs.solve_last_prime_quadratic(25, 43, 1000) is None

    def test_last_prime_tail_finds_higher_exponent_solution(self) -> None:
        # Synthetic prefix A = 50, S = 67, p = 3, e = 2 (p^4 = 81, sigma(81) = 121):
        # 67 * 121 = 8107 = 2 * (50 * 81) + 1? Wait: 2 * 4050 + 1 = 8101;
        # use A = 50, S = 67 -> 67 * 121 = 8107. Instead solve 121 * S = 162 * A + 1:
        # 121 * 67 = 8107, 8106 / 162 = 50.037 (not int).
        # Find exact integer solution to 121 * S - 162 * A = 1:
        # 121 * 4 = 484 = 3 * 162 - 2 -> 121 * 123 = 14883 = 162 * 91 + 141...
        # Extended Euclidean: pow(121, -1, 162) = 121^-1 mod 162.
        s_val = pow(121, -1, 162)
        a_val = (121 * s_val - 1) // 162
        assert 121 * s_val == 162 * a_val + 1
        # Ensure A is odd and coprime to 3 by shifting (A, S) by k * (121, 162).
        while a_val % 3 == 0 or 2 * a_val <= s_val:
            a_val += 121
            s_val += 162
        assert 121 * s_val == 162 * a_val + 1
        assert 2 * a_val > s_val

        sols = rs.solve_last_prime_tail(a_val, s_val, a_val * 81 * 10)
        assert any(s.prime == 3 and s.half_exponent == 2 for s in sols)


class TestReferenceSearchAndFailClosed:
    @pytest.mark.parametrize("bound", [100, 10**4, 10**6, 10**8])
    def test_run_reference_search_finds_no_qpn(self, bound: int) -> None:
        summary = rs.run_reference_search(bound)
        assert summary.bound == bound
        assert summary.candidates_found == []
        assert summary.nodes_visited > 0
        assert "sieve_mod8" in summary.pruned_by_rule

    def test_run_reference_search_aborts_on_forced_factorization_failure(self) -> None:
        def failing_factor(
            n: int, *, max_steps: int = 1, prefix: str = "1"
        ) -> dict[int, int]:
            raise rs.FactorizationError(
                "Forced factorization failure for test",
                value=n,
                remainder=n,
                prefix=prefix,
            )

        with pytest.raises(rs.FactorizationError) as exc_info:
            rs.run_reference_search(10**4, factor_fn=failing_factor)
        assert "Forced factorization failure" in str(exc_info.value)
        assert "branch_prefix=" in str(exc_info.value)

    def test_run_reference_search_aborts_on_node_budget_exceeded(self) -> None:
        with pytest.raises(rs.ResourceLimitError, match="node budget exceeded"):
            rs.run_reference_search(10**6, max_nodes=2)


class TestProofTreeEmissionAndVerification:
    @pytest.mark.parametrize("bound", [100, 1000, 10**6, 10**8])
    def test_emit_proof_tree_passes_local_and_lean_checker(
        self, tmp_path: Path, bound: int
    ) -> None:
        cert = rs.emit_proof_tree(bound)
        ok, msg = rs.verify_tree_locally(cert)
        assert ok, msg

        out_file = rs.write_proof_tree_json(cert, tmp_path / f"tree_{bound}.json")
        reloaded = json.loads(out_file.read_text(encoding="utf-8"))
        assert reloaded["bound"] == str(bound)

        if find_lean_validator():
            assert verify_proof_tree_file(str(out_file)) is True

    def test_emit_proof_tree_10_to_10_passes_verification(self, tmp_path: Path) -> None:
        bound = 10**10
        cert = rs.emit_proof_tree(bound)
        out_file = rs.write_proof_tree_json(cert, tmp_path / "tree_1e10.json")
        assert out_file.is_file()
        assert out_file.stat().st_size > 0

        if find_lean_validator():
            assert verify_proof_tree_file(str(out_file)) is True
        else:
            ok, msg = rs.verify_tree_locally(cert)
            assert ok, msg

    def test_emit_proof_tree_aborts_on_forced_factorization_failure(self) -> None:
        def failing_factor(
            n: int, *, max_steps: int = 1, prefix: str = "1"
        ) -> dict[int, int]:
            raise rs.FactorizationError(
                "Simulated unfactored sigma(p^(2e))",
                value=n,
                remainder=n,
                prefix=prefix,
            )

        with pytest.raises(rs.FactorizationError, match="Simulated unfactored"):
            rs.emit_proof_tree(1000, factor_fn=failing_factor)

    @pytest.mark.parametrize(
        "bad_cert,expected_fragment",
        [
            (
                {
                    "bound": "100",
                    "tree": {
                        "node": "split_bipartition",
                        "z_max": 10,
                        "children": [],
                    },
                },
                "missing required suffix child",
            ),
            (
                {
                    "bound": "100",
                    "tree": {
                        "node": "leaf",
                        "reason": {"kind": "target_bound"},
                    },
                },
                "target_bound failed",
            ),
            (
                {
                    "bound": "100",
                    "tree": {
                        "node": "leaf",
                        "reason": {"kind": "cdg_forced_cascade"},
                    },
                },
                "unsound or unknown leaf",
            ),
            (
                {
                    "bound": "25",
                    "tree": {
                        "node": "split_prime_power",
                        "p": 5,
                        "e": 1,
                        "not_div": {
                            "node": "split_bipartition",
                            "z_max": 5,
                            "children": [
                                {
                                    "z": 1,
                                    "tree": {
                                        "node": "leaf",
                                        "reason": {"kind": "direct_check"},
                                    },
                                },
                                {
                                    "z": 3,
                                    "tree": {
                                        "node": "leaf",
                                        "reason": {"kind": "direct_check"},
                                    },
                                },
                            ],
                        },
                        "exact": {
                            "node": "leaf",
                            "reason": {"kind": "sieve_mod8", "p": 5, "e": 1, "q": 29},
                        },
                        "higher": {"node": "leaf", "reason": {"kind": "target_bound"}},
                    },
                },
                "sieve_mod8",
            ),
        ],
    )
    def test_local_checker_rejects_tampered_trees(
        self, bad_cert: dict, expected_fragment: str
    ) -> None:
        ok, msg = rs.verify_tree_locally(bad_cert)
        assert ok is False
        assert expected_fragment in msg

    def test_local_checker_exact_error_paths(self) -> None:
        # 1. Root-level failure formats as "root: ...".
        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {"node": "leaf", "reason": {"kind": "target_bound"}},
            }
        )
        assert ok is False
        assert msg == "root: target_bound failed (1 <= 100)"

        # 2. Nested split_prime_power -> not_div -> split_bipartition -> [z=1] failure.
        ok, msg = rs.verify_tree_locally(
            {
                "bound": "25",
                "tree": {
                    "node": "split_prime_power",
                    "p": 3,
                    "e": 1,
                    "not_div": {
                        "node": "split_prime_power",
                        "p": 5,
                        "e": 1,
                        "not_div": {
                            "node": "split_bipartition",
                            "z_max": 5,
                            "children": [
                                {
                                    "z": 1,
                                    "tree": {
                                        "node": "leaf",
                                        "reason": {"kind": "target_bound"},
                                    },
                                }
                            ],
                        },
                        "exact": {"node": "leaf", "reason": {"kind": "target_bound"}},
                        "higher": {"node": "leaf", "reason": {"kind": "target_bound"}},
                    },
                    "exact": {"node": "leaf", "reason": {"kind": "target_bound"}},
                    "higher": {"node": "leaf", "reason": {"kind": "target_bound"}},
                },
            }
        )
        assert ok is False
        assert msg == (
            "root -> splitPrimePower(p=3,e=1).not_div"
            " -> splitPrimePower(p=5,e=1).not_div[z=1]: target_bound failed (1 <= 25)"
        )

        # 3. split_prime_power e == 1 "already has higher constraint" includes current split suffix.
        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {
                    "node": "split_prime_power",
                    "p": 3,
                    "e": 1,
                    "not_div": {
                        "node": "split_bipartition",
                        "z_max": 10,
                        "children": [
                            {
                                "z": z,
                                "tree": {
                                    "node": "leaf",
                                    "reason": {"kind": "direct_check"},
                                },
                            }
                            for z in (1, 5, 7)
                        ],
                    },
                    "exact": {
                        "node": "leaf",
                        "reason": {"kind": "sieve_mod8", "p": 3, "e": 1, "q": 13},
                    },
                    "higher": {
                        "node": "split_prime_power",
                        "p": 3,
                        "e": 1,
                        "not_div": {
                            "node": "leaf",
                            "reason": {"kind": "target_bound"},
                        },
                        "exact": {"node": "leaf", "reason": {"kind": "target_bound"}},
                        "higher": {"node": "leaf", "reason": {"kind": "target_bound"}},
                    },
                },
            }
        )
        assert ok is False
        assert msg == (
            "root -> splitPrimePower(p=3,e=1).higher"
            " -> splitPrimePower(p=3,e=1): prime 3 already has higher constraint"
        )

        # 4. split_prime_power e > 1 "missing prior constraint" includes current split suffix.
        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {
                    "node": "split_prime_power",
                    "p": 3,
                    "e": 2,
                    "exact": {"node": "leaf", "reason": {"kind": "target_bound"}},
                    "higher": {"node": "leaf", "reason": {"kind": "target_bound"}},
                },
            }
        )
        assert ok is False
        assert msg == (
            "root -> splitPrimePower(p=3,e=2): missing prior constraint 3^4 | N"
        )

        # 5. split_min_prime branches (.no_more, [p=...], .tail).
        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {
                    "node": "split_min_prime",
                    "p_max": 3,
                    "no_more": {"node": "leaf", "reason": {"kind": "target_bound"}},
                    "children": [
                        {
                            "p": 3,
                            "tree": {
                                "node": "leaf",
                                "reason": {"kind": "target_bound"},
                            },
                        }
                    ],
                    "tail": {"node": "leaf", "reason": {"kind": "target_bound"}},
                },
            }
        )
        assert ok is False
        assert msg == "root.no_more: target_bound failed (1 <= 100)"

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {
                    "node": "split_min_prime",
                    "p_max": 3,
                    "no_more": {"node": "leaf", "reason": {"kind": "direct_check"}},
                    "children": [
                        {
                            "p": 3,
                            "tree": {
                                "node": "leaf",
                                "reason": {"kind": "target_bound"},
                            },
                        }
                    ],
                    "tail": {"node": "leaf", "reason": {"kind": "target_bound"}},
                },
            }
        )
        assert ok is False
        assert msg == "root[p=3]: target_bound failed (9 <= 100)"

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {
                    "node": "split_min_prime",
                    "p_max": 3,
                    "no_more": {"node": "leaf", "reason": {"kind": "direct_check"}},
                    "children": [
                        {
                            "p": 3,
                            "tree": {
                                "node": "leaf",
                                "reason": {"kind": "euler_ceiling"},
                            },
                        }
                    ],
                    "tail": {"node": "leaf", "reason": {"kind": "target_bound"}},
                },
            }
        )
        assert ok is False
        assert msg == "root[p=3]: euler_ceiling failed"

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "8",
                "tree": {
                    "node": "split_min_prime",
                    "p_max": 3,
                    "no_more": {"node": "leaf", "reason": {"kind": "direct_check"}},
                    "children": [
                        {
                            "p": 3,
                            "tree": {
                                "node": "leaf",
                                "reason": {"kind": "target_bound"},
                            },
                        }
                    ],
                    "tail": {"node": "leaf", "reason": {"kind": "target_bound"}},
                },
            }
        )
        assert ok is False
        assert msg == "root.tail: target_bound failed (1 <= 8)"

    def test_format_verify_path_handles_deep_spine_iteratively(self) -> None:
        depth = max(sys.getrecursionlimit() + 500, 1500)
        path_node: tuple[object, ...] | None = None
        for idx in range(depth):
            path_node = (path_node, "split", 2 * idx + 3, 1, "not_div")
        path_node = (path_node, "bipart", 7)

        formatted = rs._format_verify_path(path_node)
        assert formatted.startswith("root -> splitPrimePower(p=3,e=1).not_div")
        assert formatted.endswith(
            f" -> splitPrimePower(p={2 * (depth - 1) + 3},e=1).not_div[z=7]"
        )
        assert formatted.count(" -> splitPrimePower(") == depth

    def test_verify_tree_locally_memory_ceiling_at_10_to_8(self) -> None:
        cert = rs.emit_proof_tree(10**8)
        was_tracing = tracemalloc.is_tracing()
        if not was_tracing:
            tracemalloc.start()
        try:
            tracemalloc.reset_peak()
            ok, msg = rs.verify_tree_locally(cert)
            _, peak_bytes = tracemalloc.get_traced_memory()
        finally:
            if not was_tracing:
                tracemalloc.stop()

        assert ok, msg
        # Previously ~55 MiB due to O(D^2) eager path strings; linked tuples stay < 5 MiB.
        assert peak_bytes < 5 * 1024 * 1024, (
            f"verify_tree_locally peak memory {peak_bytes / (1024 * 1024):.2f} MiB "
            "exceeded 5 MiB ceiling"
        )


class TestCrossCheckWithRustEmitterAndBruteForce:
    @pytest.mark.parametrize("bound", [100, 1000, 10000])
    def test_reference_search_agrees_with_brute_force_and_proof_tree(
        self, bound: int
    ) -> None:
        # Brute-force check over all odd perfect squares <= bound.
        brute_force_qpns = [
            z * z
            for z in range(1, math.isqrt(bound) + 1, 2)
            if rs.sigma_int_verified(z * z) == 2 * z * z + 1
        ]
        summary = rs.run_reference_search(bound)
        cert = rs.emit_proof_tree(bound)
        ok, msg = rs.verify_tree_locally(cert)

        assert brute_force_qpns == []
        assert summary.candidates_found == brute_force_qpns
        assert ok, msg
        # Root splits on p = 3, e = 1 matching dfs_tree.rs:L2541-L2544.
        assert cert["tree"]["node"] == "split_prime_power"
        assert cert["tree"]["p"] == 3
        assert cert["tree"]["e"] == 1
        assert cert["tree"]["not_div"]["node"] == "split_prime_power"
        assert cert["tree"]["not_div"]["p"] == 5

    @pytest.mark.parametrize("bound", [100, 1000])
    def test_cross_check_against_rust_engine_emitter_when_built(
        self, tmp_path: Path, bound: int
    ) -> None:
        engine = _find_rust_engine_binary()
        if engine is None:
            pytest.skip("Compiled Rust ualbf_engine binary not built")

        rust_out = tmp_path / f"rust_tree_{bound}.json"
        proc = subprocess.run(
            [str(engine), "--emit-proof-tree", str(bound), str(rust_out)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, proc.stderr

        rust_cert = json.loads(rust_out.read_text(encoding="utf-8"))
        py_cert = rs.emit_proof_tree(bound)

        ok_rust, msg_rust = rs.verify_tree_locally(rust_cert)
        ok_py, msg_py = rs.verify_tree_locally(py_cert)
        assert ok_rust, msg_rust
        assert ok_py, msg_py
        assert rust_cert["bound"] == py_cert["bound"] == str(bound)
        assert py_cert["tree"]["p"] == 3
        if rust_cert["tree"]["node"] == "split_prime_power":
            assert rust_cert["tree"]["p"] == 3
        else:
            assert rust_cert["tree"]["node"] == "leaf"


class TestCLIAndPackagingIntegration:
    def test_parse_bound_formats(self) -> None:
        assert rs.parse_bound("1000") == 1000
        assert rs.parse_bound("1_000_000") == 1_000_000
        assert rs.parse_bound("10^6") == 10**6
        with pytest.raises(ValueError):
            rs.parse_bound("0")
        with pytest.raises(ValueError):
            rs.parse_bound("10^x")
        with pytest.raises(ValueError):
            rs.parse_bound("not_a_number")

    def test_cli_proof_tree_and_search_modes(self, tmp_path: Path) -> None:
        out_path = tmp_path / "cli_tree.json"
        rc = rs.main(["--bound", "10^4", "--output", str(out_path)])
        assert rc == 0
        cert = json.loads(out_path.read_text(encoding="utf-8"))
        ok, msg = rs.verify_tree_locally(cert)
        assert ok, msg

        proc = subprocess.run(
            [
                sys.executable,
                str(PROJECT_ROOT / "reference_search.py"),
                "--bound",
                "10^4",
                "--mode",
                "search",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, proc.stderr
        payload = json.loads(proc.stdout)
        assert payload["bound"] == "10000"
        assert payload["candidates_found"] == []

    def test_cli_exits_nonzero_on_factorization_failure_or_invalid_bound(
        self, tmp_path: Path
    ) -> None:
        # Force factorization step budget failure via CLI.
        proc = subprocess.run(
            [
                sys.executable,
                str(PROJECT_ROOT / "reference_search.py"),
                "--bound",
                "10^6",
                "--max-factor-steps",
                "1",
                "--output",
                str(tmp_path / "should_not_exist.json"),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode != 0
        assert "unfactored_integer=" in proc.stderr
        assert "branch_prefix=" in proc.stderr
        assert not (tmp_path / "should_not_exist.json").exists()

        assert rs.main(["--bound", "0"]) != 0

    def test_cli_verify_rejects_missing_output_fail_fast(
        self,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        def _unexpected_emit(*args: object, **kwargs: object) -> dict[str, object]:
            raise AssertionError(
                "emit_proof_tree should not run when --verify lacks --output"
            )

        monkeypatch.setattr(rs, "emit_proof_tree", _unexpected_emit)

        rc = rs.main(["--bound", "10^4", "--verify"])
        captured = capsys.readouterr()
        assert rc == cli_util.EXIT_CONFIG_ERROR
        assert "ERROR:" in captured.err
        assert "--output" in captured.err
        assert "Traceback" not in captured.err

    def test_cli_verify_rejects_search_mode_fail_fast(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        def _unexpected_search(*args: object, **kwargs: object) -> object:
            raise AssertionError("run_reference_search should not run with --verify")

        monkeypatch.setattr(rs, "run_reference_search", _unexpected_search)

        for argv in (
            ["--bound", "10^4", "--mode", "search", "--verify"],
            [
                "--bound",
                "10^4",
                "--mode",
                "search",
                "--output",
                str(tmp_path / "unused.json"),
                "--verify",
            ],
        ):
            rc = rs.main(argv)
            captured = capsys.readouterr()
            assert rc == cli_util.EXIT_CONFIG_ERROR
            assert "ERROR:" in captured.err
            assert "--mode proof-tree" in captured.err
            assert "Traceback" not in captured.err

    def test_cli_verify_handles_cli_input_error_cleanly(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        out_path = tmp_path / "verified_err.json"

        def _fail_verify(path: str) -> None:
            raise cli_util.CLIInputError(
                "ERROR: Compiled Lean 4 validator binary not found.",
                hint="Build it with: cd ualbf-project && make lean",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )

        monkeypatch.setattr(rs.verify_cert, "verify_proof_tree_file", _fail_verify)

        rc = rs.main(["--bound", "10^4", "--output", str(out_path), "--verify"])
        captured = capsys.readouterr()
        assert rc == cli_util.EXIT_RUNTIME_IO_ERROR
        assert "ERROR: Compiled Lean 4 validator binary not found." in captured.err
        assert "ERROR: ERROR:" not in captured.err
        assert "Hint: Build it with: cd ualbf-project && make lean" in captured.err
        assert "Traceback" not in captured.err

    def test_cli_invalid_bipartition_threshold_returns_config_error_without_traceback(
        self,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        rc = rs.main(["--bound", "10^4", "--bipartition-threshold", "0"])
        captured = capsys.readouterr()
        assert rc == cli_util.EXIT_CONFIG_ERROR
        assert "ERROR: bipartition_threshold must be >= 1, got 0" in captured.err
        assert "Traceback" not in captured.err

        proc = subprocess.run(
            [
                sys.executable,
                str(PROJECT_ROOT / "reference_search.py"),
                "--bound",
                "10^4",
                "--bipartition-threshold",
                "0",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == cli_util.EXIT_CONFIG_ERROR
        assert "ERROR: bipartition_threshold must be >= 1, got 0" in proc.stderr
        assert "Traceback" not in proc.stderr

    def test_cli_output_with_verify_succeeds(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        out_path = tmp_path / "verified_ok.json"
        verified_paths: list[str] = []

        def _ok_verify(path: str) -> None:
            verified_paths.append(path)

        monkeypatch.setattr(rs.verify_cert, "verify_proof_tree_file", _ok_verify)

        rc = rs.main(["--bound", "10^4", "--output", str(out_path), "--verify"])
        captured = capsys.readouterr()
        assert rc == 0
        assert captured.err == ""
        assert out_path.is_file()
        assert verified_paths == [str(out_path)]

    def test_cli_search_mode_rejects_output_flag(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        def _unexpected_search(*args: object, **kwargs: object) -> object:
            raise AssertionError("run_reference_search should not run with --output")

        monkeypatch.setattr(rs, "run_reference_search", _unexpected_search)

        out_path = tmp_path / "unused.json"
        rc = rs.main(["--bound", "10^4", "--mode", "search", "--output", str(out_path)])
        captured = capsys.readouterr()
        assert rc == cli_util.EXIT_CONFIG_ERROR
        assert "ERROR:" in captured.err
        assert "--output" in captured.err
        assert not out_path.exists()

        rc_json = rs.main(
            [
                "--bound",
                "10^4",
                "--mode",
                "search",
                "--output",
                str(out_path),
                "--json",
            ]
        )
        captured_json = capsys.readouterr()
        assert rc_json == cli_util.EXIT_CONFIG_ERROR
        assert captured_json.err == ""
        payload = json.loads(captured_json.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "reference_search"
        assert payload["mode"] == "search"
        assert payload["exit_code"] == cli_util.EXIT_CONFIG_ERROR
        assert payload["error_code"] == "config_error"
        assert "--output" in payload["message"]

    def test_cli_directory_and_unwritable_output_fail_cleanly_without_traceback(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        # Directory output path fails cleanly with EXIT_RUNTIME_IO_ERROR
        rc_dir = rs.main(["--bound", "100", "--output", str(tmp_path)])
        captured_dir = capsys.readouterr()
        assert rc_dir == cli_util.EXIT_RUNTIME_IO_ERROR
        assert "ERROR:" in captured_dir.err
        assert "Traceback" not in captured_dir.err

        rc_dir_json = rs.main(["--bound", "100", "--output", str(tmp_path), "--json"])
        captured_dir_json = capsys.readouterr()
        assert rc_dir_json == cli_util.EXIT_RUNTIME_IO_ERROR
        assert captured_dir_json.err == ""
        payload = json.loads(captured_dir_json.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "reference_search"
        assert payload["exit_code"] == cli_util.EXIT_RUNTIME_IO_ERROR
        assert payload["error_code"] == "io_error"

        # Unwritable path (simulated PermissionError) fails cleanly
        def _deny_write(cert: dict[str, object], output_path: object) -> Path:
            raise PermissionError(13, "Permission denied", str(output_path))

        monkeypatch.setattr(rs, "write_proof_tree_json", _deny_write)
        rc_perm = rs.main(["--bound", "100", "--output", str(tmp_path / "denied.json")])
        captured_perm = capsys.readouterr()
        assert rc_perm == cli_util.EXIT_RUNTIME_IO_ERROR
        assert "Permission denied" in captured_perm.err
        assert "Traceback" not in captured_perm.err

    def test_cli_preserves_cli_input_error_exit_code_in_text_and_json_modes(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        out_path = tmp_path / "cfg_err.json"

        def _fail_config(path: str) -> None:
            raise cli_util.CLIInputError(
                "ERROR: Invalid proof-tree config.",
                hint="Check flags.",
                error_code="config_error",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )

        monkeypatch.setattr(rs.verify_cert, "verify_proof_tree_file", _fail_config)

        rc_text = rs.main(["--bound", "100", "--output", str(out_path), "--verify"])
        captured_text = capsys.readouterr()
        assert rc_text == cli_util.EXIT_CONFIG_ERROR
        assert "ERROR: Invalid proof-tree config." in captured_text.err
        assert "Hint: Check flags." in captured_text.err

        rc_json = rs.main(
            ["--bound", "100", "--output", str(out_path), "--verify", "--json"]
        )
        captured_json = capsys.readouterr()
        assert rc_json == cli_util.EXIT_CONFIG_ERROR
        assert captured_json.err == ""
        payload = json.loads(captured_json.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "reference_search"
        assert payload["exit_code"] == cli_util.EXIT_CONFIG_ERROR
        assert payload["error_code"] == "config_error"
        assert payload["hint"] == "Check flags."

    def test_cli_json_success_envelopes_for_search_and_proof_tree_modes(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        rc_search = rs.main(["--bound", "10^4", "--mode", "search", "--json"])
        captured_search = capsys.readouterr()
        assert rc_search == 0
        assert captured_search.err == ""
        search_payload = json.loads(captured_search.out)
        assert search_payload["status"] == "ok"
        assert search_payload["tool"] == "reference_search"
        assert search_payload["mode"] == "search"
        assert search_payload["exit_code"] == 0
        assert search_payload["summary"]["bound"] == "10000"
        assert search_payload["summary"]["candidates_found"] == []

        out_path = tmp_path / "json_tree.json"
        monkeypatch.setattr(
            rs.verify_cert,
            "verify_proof_tree_file",
            lambda path: print("verified ok"),
        )
        rc_pt = rs.main(
            ["--bound", "10^4", "--output", str(out_path), "--verify", "--json"]
        )
        captured_pt = capsys.readouterr()
        assert rc_pt == 0
        assert captured_pt.err == ""
        pt_payload = json.loads(captured_pt.out)
        assert pt_payload["status"] == "ok"
        assert pt_payload["tool"] == "reference_search"
        assert pt_payload["mode"] == "proof-tree"
        assert pt_payload["exit_code"] == 0
        assert pt_payload["summary"]["bound"] == "10000"
        assert pt_payload["summary"]["output_path"] == str(out_path)
        assert pt_payload["summary"]["verified"] is True

    def test_pyproject_registers_reference_search_with_zero_new_dependencies(
        self,
    ) -> None:
        pyproject = tomllib.loads(
            (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8")
        )
        assert pyproject["project"]["dependencies"] == ["cryptography"]
        assert "reference_search" in pyproject["tool"]["setuptools"]["py-modules"]

    def test_makefile_defines_reference_proof_tree_target(self) -> None:
        makefile = (PROJECT_ROOT / "Makefile").read_text(encoding="utf-8")
        assert re.search(
            r"^REF_PROOF_TREE_BOUND\s*\?=\s*1000000\s*$", makefile, re.MULTILINE
        )
        assert re.search(
            r"^REF_PROOF_TREE_OUT\s*\?=\s*target/ref_proof_tree_\$\(REF_PROOF_TREE_BOUND\)\.json\s*$",
            makefile,
            re.MULTILINE,
        )
        assert re.search(r"^\.PHONY:.*\breference-proof-tree\b", makefile, re.MULTILINE)
        assert re.search(r"^reference-proof-tree:\s*lean\s*##", makefile, re.MULTILINE)
        assert "python3 reference_search.py" in makefile
        assert "verify_cert.py --proof-tree" in makefile

    @pytest.mark.parametrize(
        "e,expected_ok", [(2, True), (3, True), (1, False), (4, False)]
    )
    def test_verify_tree_locally_mod8_exp_bound_p17(
        self, e: int, expected_ok: bool
    ) -> None:
        leaf_target = {"node": "leaf", "reason": {"kind": "target_bound"}}
        leaf_mod8 = {
            "node": "leaf",
            "reason": {"kind": "mod8_exp_bound", "p": 17, "e": e},
        }
        not_div_root = {
            "node": "split_bipartition",
            "z_max": 2,
            "children": [
                {
                    "z": 1,
                    "tree": {"node": "leaf", "reason": {"kind": "direct_check"}},
                }
            ],
        }
        subtree: dict = leaf_target
        for cur_e in range(e, 0, -1):
            subtree = {
                "node": "split_prime_power",
                "p": 17,
                "e": cur_e,
                "not_div": not_div_root if cur_e == 1 else leaf_target,
                "exact": leaf_mod8 if cur_e == e else leaf_target,
                "higher": subtree,
            }
        ok, msg = rs.verify_tree_locally({"bound": "8", "tree": subtree})
        assert ok is expected_ok, f"p=17, e={e}: got ok={ok}, msg={msg}"

    def test_emit_proof_tree_emits_mod8_exp_bound_before_factorization(self) -> None:
        factored_values: list[int] = []

        def tracking_factor(
            n: int, *, max_steps: int = 200_000, prefix: str = "1"
        ) -> dict[int, int]:
            factored_values.append(n)
            return rs.factor_integer_verified(n, max_steps=max_steps, prefix=prefix)

        cert = rs.emit_proof_tree(10**5, factor_fn=tracking_factor)
        ok, msg = rs.verify_tree_locally(cert)
        assert ok, msg
        serialized = json.dumps(cert)
        assert '"mod8_exp_bound"' in serialized
        # sigma(3^2) = 13 and sigma(5^2) = 31 must NOT be factored because
        # mod8_exp_bound closes (3, 1) and (5, 1) before get_sigma_and_bad_mod8.
        assert rs.sigma_prime_power(3, 2) not in factored_values
        assert rs.sigma_prime_power(5, 2) not in factored_values


class TestVerifierLeafRuleDispatch:
    """Direct tests for table-driven leaf checkers in `reference_search_lib.verifier`."""

    def test_abundancy_overflow_and_tail_bound(self) -> None:
        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {"node": "leaf", "reason": {"kind": "abundancy_overflow"}},
            }
        )
        assert ok is False
        assert "abundancy_overflow failed" in msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "8",
                "tree": {
                    "node": "leaf",
                    "reason": {
                        "kind": "abundancy_tail_bound",
                        "qs": [],
                        "threshold": 3,
                    },
                },
            }
        )
        assert ok is True, msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {
                    "node": "leaf",
                    "reason": {
                        "kind": "abundancy_tail_bound",
                        "qs": [],
                        "threshold": 3,
                    },
                },
            }
        )
        assert ok is False
        assert "abundancy_tail_bound(qs=[], threshold=3) failed" in msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "8",
                "tree": {
                    "node": "leaf",
                    "reason": {
                        "kind": "abundancy_starvation",
                        "qs": [],
                        "threshold": 3,
                    },
                },
            }
        )
        assert ok is True, msg

    def test_single_prime_quadratic_and_two_prime_terminal(self) -> None:
        ok, msg = rs.verify_tree_locally(
            {
                "bound": "80",
                "tree": {"node": "leaf", "reason": {"kind": "single_prime_quadratic"}},
            }
        )
        assert ok is True, msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {"node": "leaf", "reason": {"kind": "single_prime_quadratic"}},
            }
        )
        assert ok is False
        assert "single_prime_quadratic failed" in msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "728",
                "tree": {
                    "node": "leaf",
                    "reason": {"kind": "two_prime_terminal", "p_lo": 3, "p_hi": 11},
                },
            }
        )
        assert ok is True, msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "1000",
                "tree": {
                    "node": "leaf",
                    "reason": {"kind": "two_prime_terminal", "p_lo": 3, "p_hi": 3},
                },
            }
        )
        assert ok is False
        assert "two_prime_terminal preconditions failed" in msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "6560",
                "tree": {
                    "node": "leaf",
                    "reason": {"kind": "three_prime_terminal", "p_lo": 3, "p_hi": 9},
                },
            }
        )
        assert ok is True, msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "7000",
                "tree": {
                    "node": "leaf",
                    "reason": {"kind": "three_prime_terminal", "p_lo": 3, "p_hi": 9},
                },
            }
        )
        assert ok is False
        assert "three_prime_terminal preconditions failed" in msg

    def test_omega_component_and_sieve_leaf_checkers(self) -> None:
        # coprime3_omega8 and div3_omega7 preconditions fail at root (3 not excluded/assigned).
        for kind in ("coprime3_omega8", "div3_omega7"):
            ok, msg = rs.verify_tree_locally(
                {
                    "bound": "100",
                    "tree": {
                        "node": "leaf",
                        "reason": {
                            "kind": kind,
                            "prime_limit": 10,
                            "components": [3, 5, 7],
                        },
                    },
                }
            )
            assert ok is False
            assert f"{kind} preconditions failed" in msg

        # sieve_mod3, sieve_mod5, touchard_mod24 rejections at root.
        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {
                    "node": "leaf",
                    "reason": {"kind": "sieve_mod3", "p": 3, "e": 1},
                },
            }
        )
        assert ok is False
        assert "sieve_mod3(p=3, e=1) invalid" in msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {
                    "node": "leaf",
                    "reason": {"kind": "sieve_mod5", "p": 5, "e": 1},
                },
            }
        )
        assert ok is False
        assert "sieve_mod5(p=5, e=1) invalid" in msg

        ok, msg = rs.verify_tree_locally(
            {
                "bound": "100",
                "tree": {"node": "leaf", "reason": {"kind": "touchard_mod24"}},
            }
        )
        assert ok is False
        assert "touchard_mod24 failed" in msg
