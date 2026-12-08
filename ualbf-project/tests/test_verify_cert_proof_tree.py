"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib  # noqa: F401
import json  # noqa: F401
import os  # noqa: F401
import subprocess  # noqa: F401
import sys  # noqa: F401
import tempfile  # noqa: F401
from unittest import mock  # noqa: F401
import pytest  # type: ignore

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # type: ignore  # noqa: E402, F401
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # type: ignore  # noqa: E402, F401
    Encoding,
    PublicFormat,
)

import cert_util  # noqa: E402, F401
from cert_util import (  # noqa: E402, F401
    CertificateValidationError,
    load_and_validate_cert,
)
from verify_cert import (  # noqa: E402, F401
    check_continuity,
    verify_certificate,
    verify_telemetry_paths,
    verify_trace_file,
)
from verify_cert_helpers import (  # noqa: E402, F401
    _CURRENT_EXPECTED_LOGIC_HASH,
    build_cert,
    make_manifest,
    mock_hash_tcb,
    sign_payload,
    write_files,
    write_mock_manifest_files,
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
        assert (
            expected_fragment in combined
        ), f"Expected '{expected_fragment}' in:\n{combined}"
