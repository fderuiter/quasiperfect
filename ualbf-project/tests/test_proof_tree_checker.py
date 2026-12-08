"""
Standalone tests for Lean 4 proof-tree certificate verification via verify_cert.py.

These tests do not require `cryptography` or Ed25519 signing: they exercise
the formally verified Lean 4 proof-tree checker (`validator --proof-tree`)
end-to-end through `verify_cert.py --proof-tree`.
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path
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


class TestProofTreeWorkflowDiscovery:
    def _project_root(self) -> Path:
        return Path(__file__).resolve().parent.parent

    def test_makefile_defines_proof_tree_target(self):
        makefile_path = self._project_root() / "Makefile"
        content = makefile_path.read_text(encoding="utf-8")

        assert re.search(
            r"^PROOF_TREE_BOUND\s*\?=\s*1000\s*$", content, re.MULTILINE
        ), "Makefile must define overridable PROOF_TREE_BOUND ?= 1000"
        assert re.search(
            r"^PROOF_TREE_OUT\s*\?=\s*target/proof_tree_\$\(PROOF_TREE_BOUND\)\.json\s*$",
            content,
            re.MULTILINE,
        ), "Makefile must define overridable PROOF_TREE_OUT under target/"
        assert re.search(
            r"^\.PHONY:.*\bproof-tree\b", content, re.MULTILINE
        ), "Makefile .PHONY must include proof-tree"
        assert re.search(
            r"^proof-tree:\s*all\s*##", content, re.MULTILINE
        ), "Makefile must define proof-tree target depending on all with help text"
        assert "CARGO_TARGET_DIR" in content
        assert "--emit-proof-tree" in content
        assert "verify_cert.py --proof-tree" in content

    def test_readme_documents_proof_tree_quickstart(self):
        readme_path = self._project_root().parent / "README.md"
        content = readme_path.read_text(encoding="utf-8")

        assert (
            "- [Proof-Tree Certificate Quickstart](#proof-tree-certificate-quickstart)"
            in content
        )
        assert "## Proof-Tree Certificate Quickstart" in content
        assert "make proof-tree" in content
        assert "PROOF_TREE_BOUND" in content
        assert "PROOF_TREE_OUT" in content
        assert "--emit-proof-tree" in content
        assert "verify_cert.py --proof-tree" in content
        assert "ualbf-project/TCB.md" in content
        assert content.index("## Proof-Tree Certificate Quickstart") < content.index(
            "## Running"
        )
