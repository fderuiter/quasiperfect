"""
Standalone tests for Lean 4 proof-tree certificate verification via verify_cert.py.

These tests do not require `cryptography` or Ed25519 signing: they exercise
the formally verified Lean 4 proof-tree checker (`validator --proof-tree`)
end-to-end through `verify_cert.py --proof-tree`.
"""

import json
import os
import subprocess
import sys
import pytest  # type: ignore

from verify_cert import find_lean_validator


def _valid_small_tree() -> dict:
    return {
        "bound": "8",
        "tree": {
            "node": "split_bipartition",
            "z_max": 2,
            "children": [
                {
                    "z": 1,
                    "tree": {
                        "node": "leaf",
                        "reason": {"kind": "direct_check"},
                    },
                }
            ],
        },
    }


def _verify_cert_script() -> str:
    return os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "verify_cert.py",
    )


class TestStandaloneProofTreeVerification:
    def test_valid_proof_tree_cli_passes(self, tmp_path):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        cert_file = tmp_path / "proof_tree_100.json"
        cert_file.write_text(json.dumps(_valid_small_tree()), encoding="utf-8")

        proc = subprocess.run(
            [sys.executable, _verify_cert_script(), "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert (
            proc.returncode == 0
        ), f"Expected pass, got rc={proc.returncode}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        assert "no quasiperfect number exists for N" in proc.stdout

    @pytest.mark.parametrize(
        "name,payload,expected_fragment",
        [
            (
                "missing_child",
                {
                    "bound": "100",
                    "tree": {
                        "node": "split_bipartition",
                        "z_max": 10,
                        "children": [],
                    },
                },
                "missing required suffix child branch",
            ),
            (
                "altered_prime_witness",
                {
                    "bound": "100",
                    "tree": {
                        "node": "split_prime_power",
                        "p": 3,
                        "e": 1,
                        "not_div": {
                            "node": "leaf",
                            "reason": {"kind": "sieve_odd_square", "q": 9, "k": 1},
                        },
                        "exact": {"node": "leaf", "reason": {"kind": "rule_a"}},
                        "higher": {"node": "leaf", "reason": {"kind": "rule_a"}},
                    },
                },
                "splitPrimePower(p=3,e=1).not_div",
            ),
            (
                "cdg_forced_cascade",
                {
                    "bound": "100",
                    "tree": {
                        "node": "leaf",
                        "reason": {"kind": "cdg_forced_cascade"},
                    },
                },
                "cdg_forced_cascade",
            ),
            (
                "ruleB_pruning",
                {
                    "bound": "100",
                    "tree": {
                        "node": "leaf",
                        "reason": {"kind": "ruleB_pruning"},
                    },
                },
                "ruleB_pruning",
            ),
        ],
    )
    def test_tampered_or_unsound_proof_tree_rejected(
        self, tmp_path, name, payload, expected_fragment
    ):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        cert_file = tmp_path / f"bad_{name}.json"
        cert_file.write_text(json.dumps(payload), encoding="utf-8")

        proc = subprocess.run(
            [sys.executable, _verify_cert_script(), "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, f"Expected failure for {name}"
        combined = proc.stdout + proc.stderr
        assert (
            expected_fragment in combined
        ), f"Expected '{expected_fragment}' in:\n{combined}"
