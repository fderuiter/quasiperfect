"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib  # noqa: F401
import json
import os
import subprocess
import sys
import tempfile  # noqa: F401
from unittest import mock  # noqa: F401

import pytest

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # noqa: F401
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # noqa: F401
    Encoding,
    PublicFormat,
)
from verify_cert_helpers import (  # noqa: F401
    _CURRENT_EXPECTED_LOGIC_HASH,
    build_cert,
    make_manifest,
    mock_hash_tcb,
    sign_payload,
    write_files,
    write_mock_manifest_files,
)

import cert_util  # noqa: F401
from cert_util import (  # noqa: F401
    CertificateValidationError,
    load_and_validate_cert,
)
from verify_cert import (  # noqa: F401
    check_continuity,
    verify_certificate,
    verify_telemetry_paths,
    verify_trace_file,
)


class TestProofTreeVerification:
    @staticmethod
    def _valid_small_tree():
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

    def test_valid_proof_tree_cli_passes(self, tmp_path):
        from verify_cert import find_lean_validator

        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        cert_file = tmp_path / "proof_tree_100.json"
        cert_file.write_text(json.dumps(self._valid_small_tree()), encoding="utf-8")

        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        proc = subprocess.run(
            [sys.executable, verify_cert_script, "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0, (
            f"Expected pass, got rc={proc.returncode}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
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
            (
                "abundancy_tail_insufficient_kmax",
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
                },
                "abundancy_tail_bound",
            ),
            (
                "split_min_prime_missing_child",
                {
                    "bound": "100",
                    "tree": {
                        "node": "split_min_prime",
                        "p_max": 5,
                        "no_more": {
                            "node": "leaf",
                            "reason": {"kind": "direct_check"},
                        },
                        "children": [],
                        "tail": {
                            "node": "leaf",
                            "reason": {
                                "kind": "abundancy_tail_bound",
                                "qs": [7],
                                "threshold": 8,
                            },
                        },
                    },
                },
                "missing required unassigned odd prime child",
            ),
        ],
    )
    def test_tampered_or_unsound_proof_tree_rejected(
        self, tmp_path, name, payload, expected_fragment
    ):
        from verify_cert import find_lean_validator

        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        cert_file = tmp_path / f"bad_{name}.json"
        cert_file.write_text(json.dumps(payload), encoding="utf-8")

        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        proc = subprocess.run(
            [sys.executable, verify_cert_script, "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, f"Expected failure for {name}"
        combined = proc.stdout + proc.stderr
        assert expected_fragment in combined, (
            f"Expected '{expected_fragment}' in:\n{combined}"
        )

    def test_engine_emits_and_lean_verifies_proof_tree_beyond_10e12(self, tmp_path):
        from verify_cert import find_lean_validator

        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        engine_bin = os.path.join(repo_root, "target", "release", "ualbf_engine")
        if not os.path.exists(engine_bin):
            pytest.skip("Compiled release ualbf_engine binary not built")

        cert_file = tmp_path / "proof_tree_1e13.json"
        bound = "10000000000000"
        emit_proc = subprocess.run(
            [engine_bin, "--emit-proof-tree", bound, str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert emit_proc.returncode == 0, (
            f"Engine failed: rc={emit_proc.returncode}\n"
            f"stdout:\n{emit_proc.stdout}\nstderr:\n{emit_proc.stderr}"
        )

        events = []
        for line in emit_proc.stdout.splitlines():
            line = line.strip()
            if line.startswith("{"):
                events.append(json.loads(line))
        scope_events = [e for e in events if e.get("event") == "search_scope"]
        done_events = [e for e in events if e.get("event") == "done"]
        assert scope_events and scope_events[0]["exhaustive"] is True
        assert done_events and done_events[0]["exhaustive"] is True

        verify_cert_script = os.path.join(repo_root, "verify_cert.py")
        verify_proc = subprocess.run(
            [sys.executable, verify_cert_script, "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert verify_proc.returncode == 0, (
            f"Lean verification failed: rc={verify_proc.returncode}\n"
            f"stdout:\n{verify_proc.stdout}\nstderr:\n{verify_proc.stderr}"
        )
        assert f"no quasiperfect number exists for N ≤ {bound}" in verify_proc.stdout
