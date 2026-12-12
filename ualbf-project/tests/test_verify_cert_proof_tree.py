"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib
import json
import os
import subprocess
import sys
import tempfile  # noqa: F401
from typing import Any
from unittest import mock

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

import cert_util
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
                        "reason": {"kind": "abundancy_tail_bound", "k_max": 0},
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
                            "reason": {"kind": "abundancy_tail_bound", "k_max": 1},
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

    @pytest.mark.parametrize("bad_timeout", [0, -1, -0.5, float("nan")])
    def test_verify_proof_tree_file_rejects_non_positive_timeout(
        self, tmp_path, bad_timeout
    ):
        import cli_util
        from verify_cert import verify_proof_tree_file

        cert_file = tmp_path / "proof_tree.json"
        cert_file.write_text(json.dumps(self._valid_small_tree()), encoding="utf-8")

        with pytest.raises(cli_util.CLIInputError) as exc_info:
            verify_proof_tree_file(str(cert_file), timeout=bad_timeout)
        assert exc_info.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert "--proof-tree-timeout" in exc_info.value.message

    def test_combined_cert_and_proof_tree_bundle_runs_in_single_meta_and_aggregate_modes(
        self, tmp_path, monkeypatch
    ):
        import cli_util
        import verify_cert
        from verifier_lib import cli as verifier_cli

        bundle_calls: list[dict] = []

        def fake_verify_bundle(
            bundle_path,
            *,
            validator_bin=None,
            workers=None,
            checkpoint_path=None,
            timeout=None,
            expected_manifest_sha256=None,
            min_bound=None,
        ):
            bundle_calls.append(
                {
                    "bundle_path": bundle_path,
                    "validator_bin": validator_bin,
                    "workers": workers,
                    "checkpoint_path": checkpoint_path,
                    "timeout": timeout,
                    "expected_manifest_sha256": expected_manifest_sha256,
                    "min_bound": min_bound,
                }
            )
            return {
                "verified_shards": 2,
                "total_shards": 2,
                "bound": str(min_bound if min_bound is not None else 10**39),
                "manifest_sha256": expected_manifest_sha256 or "a" * 64,
            }

        monkeypatch.setattr(verify_cert, "verify_proof_tree_bundle", fake_verify_bundle)
        monkeypatch.setattr(
            verify_cert,
            "build_verified_manifest_context",
            lambda *a, **kw: mock.MagicMock(manifest_hash="mhash"),
        )
        monkeypatch.setattr(
            verify_cert, "verify_telemetry_paths", lambda *a, **kw: None
        )
        monkeypatch.setattr(
            verify_cert, "audit_verified_certificates", lambda *a, **kw: None
        )
        monkeypatch.setattr(verify_cert, "check_continuity", lambda *a, **kw: None)

        # 1) Single certificate + --proof-tree-bundle
        single_cert = tmp_path / "single_cert.json"
        single_cert.write_text(
            json.dumps({"telemetry": {"target_min_log10": 35, "target_max_log10": 37}}),
            encoding="utf-8",
        )
        monkeypatch.setattr(
            verify_cert,
            "verify_certificate",
            lambda *a, **kw: {
                "telemetry": {"target_min_log10": 35, "target_max_log10": 37}
            },
        )

        args = verifier_cli.parse_args(
            [
                "--cert",
                str(single_cert),
                "--proof-tree-bundle",
                str(tmp_path / "bundle_dir"),
                "--workers",
                "3",
                "--checkpoint",
                str(tmp_path / "ckpt.json"),
                "--proof-tree-timeout",
                "45",
                "--validator-bin",
                "/fake/validator",
            ]
        )
        run_state: dict[str, Any] = {"mode": "single_certificate", "summary": {}}
        verifier_cli._execute_verify_cli(args, run_state)
        assert len(bundle_calls) == 1
        assert bundle_calls[-1] == {
            "bundle_path": str(tmp_path / "bundle_dir"),
            "validator_bin": "/fake/validator",
            "workers": 3,
            "checkpoint_path": str(tmp_path / "ckpt.json"),
            "timeout": 45.0,
            "expected_manifest_sha256": None,
            "min_bound": 10**37,
        }
        assert run_state["summary"]["proof_tree_bundle_path"] == str(
            tmp_path / "bundle_dir"
        )
        assert run_state["summary"]["bundle"] == {
            "verified_shards": 2,
            "total_shards": 2,
            "bound": str(10**37),
            "manifest_sha256": "a" * 64,
        }

        # 2) Single certificate with embedded proof_tree_path + --proof-tree-bundle fails closed
        monkeypatch.setattr(
            verify_cert,
            "verify_certificate",
            lambda *a, **kw: {
                "telemetry": {"target_min_log10": 35, "target_max_log10": 37},
                "proof_tree_path": str(tmp_path / "embedded.json"),
            },
        )
        with pytest.raises(cli_util.CLIInputError) as conflict_exc:
            verifier_cli._execute_verify_cli(
                args, {"mode": "single_certificate", "summary": {}}
            )
        assert conflict_exc.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert "proof_tree_path" in conflict_exc.value.message

        # 3) Meta-certificate + --proof-tree-bundle
        meta_cert = tmp_path / "meta_cert.json"
        meta_cert.write_text(json.dumps({"node_certificates": []}), encoding="utf-8")
        monkeypatch.setattr(
            verify_cert,
            "verify_meta_certificate",
            lambda *a, **kw: [
                {"telemetry": {"target_min_log10": 35, "target_max_log10": 38}}
            ],
        )
        meta_args = verifier_cli.parse_args(
            [
                "--cert",
                str(meta_cert),
                "--proof-tree-bundle",
                str(tmp_path / "meta_bundle"),
                "--proof-tree-timeout",
                "12",
            ]
        )
        meta_state: dict[str, Any] = {"mode": "single_certificate", "summary": {}}
        with pytest.raises(SystemExit) as meta_exit:
            verifier_cli._execute_verify_cli(meta_args, meta_state)
        assert meta_exit.value.code == 0
        assert len(bundle_calls) == 2
        assert bundle_calls[-1]["bundle_path"] == str(tmp_path / "meta_bundle")
        assert bundle_calls[-1]["timeout"] == 12.0
        assert bundle_calls[-1]["min_bound"] == 10**38
        assert meta_state["summary"]["target_max_log10"] == 38
        assert meta_state["summary"]["bundle"] == {
            "verified_shards": 2,
            "total_shards": 2,
            "bound": str(10**38),
            "manifest_sha256": "a" * 64,
        }

        # 4) Aggregate node certs + --proof-tree-bundle
        monkeypatch.chdir(tmp_path)
        node1 = tmp_path / "node1.json"
        node2 = tmp_path / "node2.json"
        node1.write_text("{}", encoding="utf-8")
        node2.write_text("{}", encoding="utf-8")

        def fake_node_cert(path, *a, **kw):
            return {
                "manifest_hash": "mhash",
                "signature": "sig",
                "telemetry": {
                    "target_min_log10": 35 if path == str(node1) else 37,
                    "target_max_log10": 37 if path == str(node1) else 39,
                    "sieve_limit": 0,
                    "max_exponent": 0,
                    "total_branches_searched": 1,
                    "abundance_pruned": 0,
                    "raycast_pruned": 0,
                    "phase2_execution_time_ms": 1,
                    "total_execution_time_ms": 1,
                    "math_interruptions": 0,
                    "bounds_exceeded": False,
                },
            }

        monkeypatch.setattr(verify_cert, "verify_certificate", fake_node_cert)
        monkeypatch.setattr(
            cert_util, "verify_meta_certificate_envelope", lambda *a, **kw: None
        )
        agg_args = verifier_cli.parse_args(
            [
                "--cert",
                str(node1),
                str(node2),
                "--proof-tree-bundle",
                str(tmp_path / "agg_bundle"),
                "--proof-tree-timeout",
                "25",
            ]
        )
        agg_state = {"mode": "single_certificate", "summary": {}}
        with pytest.raises(SystemExit) as agg_exit:
            verifier_cli._execute_verify_cli(agg_args, agg_state)
        assert agg_exit.value.code == 0
        assert len(bundle_calls) == 3
        assert bundle_calls[-1]["bundle_path"] == str(tmp_path / "agg_bundle")
        assert bundle_calls[-1]["timeout"] == 25.0
        assert bundle_calls[-1]["min_bound"] == 10**39

    def test_combined_cert_forwards_proof_tree_timeout_only_when_set(
        self, tmp_path, monkeypatch
    ):
        import verify_cert
        from verifier_lib import cli as verifier_cli

        calls: list[tuple[str, dict]] = []

        def fake_verify_pt(path, **kwargs):
            calls.append((path, kwargs))
            return {
                "proof_tree_path": path,
                "bound": str(10**37),
                "sha256": "b" * 64,
            }

        monkeypatch.setattr(verify_cert, "verify_proof_tree_file", fake_verify_pt)
        monkeypatch.setattr(
            verify_cert,
            "build_verified_manifest_context",
            lambda *a, **kw: mock.MagicMock(manifest_hash="mhash"),
        )
        monkeypatch.setattr(
            verify_cert, "verify_telemetry_paths", lambda *a, **kw: None
        )
        monkeypatch.setattr(
            verify_cert, "audit_verified_certificates", lambda *a, **kw: None
        )
        monkeypatch.setattr(
            verify_cert,
            "verify_certificate",
            lambda *a, **kw: {
                "telemetry": {"target_min_log10": 35, "target_max_log10": 37}
            },
        )

        single_cert = tmp_path / "single_cert.json"
        single_cert.write_text("{}", encoding="utf-8")
        pt_path = str(tmp_path / "tree.json")

        # Without --proof-tree-timeout: timeout kwarg omitted
        args_no_timeout = verifier_cli.parse_args(
            ["--cert", str(single_cert), "--proof-tree", pt_path]
        )
        verifier_cli._execute_verify_cli(
            args_no_timeout, {"mode": "single_certificate", "summary": {}}
        )
        assert calls[-1] == (pt_path, {"validator_bin": None, "min_bound": 10**37})

        # With --proof-tree-timeout: timeout kwarg forwarded
        args_with_timeout = verifier_cli.parse_args(
            [
                "--cert",
                str(single_cert),
                "--proof-tree",
                pt_path,
                "--proof-tree-timeout",
                "17.5",
            ]
        )
        verifier_cli._execute_verify_cli(
            args_with_timeout, {"mode": "single_certificate", "summary": {}}
        )
        assert calls[-1] == (
            pt_path,
            {"validator_bin": None, "min_bound": 10**37, "timeout": 17.5},
        )

    def test_combined_bound_mismatch_rejected_in_single_meta_and_aggregate_modes(
        self, tmp_path, monkeypatch
    ):
        import cli_util
        import verify_cert
        from verifier_lib import cli as verifier_cli

        monkeypatch.setattr(
            verify_cert,
            "build_verified_manifest_context",
            lambda *a, **kw: mock.MagicMock(manifest_hash="mhash"),
        )
        monkeypatch.setattr(
            verify_cert, "verify_telemetry_paths", lambda *a, **kw: None
        )
        monkeypatch.setattr(
            verify_cert, "audit_verified_certificates", lambda *a, **kw: None
        )
        monkeypatch.setattr(verify_cert, "check_continuity", lambda *a, **kw: None)
        monkeypatch.setattr(
            cert_util, "verify_meta_certificate_envelope", lambda *a, **kw: None
        )

        # Return a trivial N <= 100 proof tree for 10^35..10^39 certificates
        monkeypatch.setattr(
            verify_cert,
            "verify_proof_tree_file",
            lambda path, **kw: {
                "proof_tree_path": path,
                "bound": "100",
                "sha256": "c" * 64,
            },
        )

        pt_path = str(tmp_path / "trivial_tree.json")

        # 1) Single mode
        single_cert = tmp_path / "single.json"
        single_cert.write_text("{}", encoding="utf-8")
        monkeypatch.setattr(
            verify_cert,
            "verify_certificate",
            lambda *a, **kw: {
                "telemetry": {"target_min_log10": 35, "target_max_log10": 35}
            },
        )
        args_single = verifier_cli.parse_args(
            ["--cert", str(single_cert), "--proof-tree", pt_path]
        )
        with pytest.raises(cli_util.CLIInputError) as exc_single:
            verifier_cli._execute_verify_cli(
                args_single, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_single.value.error_code == "proof_tree_bound_mismatch"
        assert "10^35" in exc_single.value.message

        # 2) Meta mode
        meta_cert = tmp_path / "meta.json"
        meta_cert.write_text(json.dumps({"node_certificates": []}), encoding="utf-8")
        monkeypatch.setattr(
            verify_cert,
            "verify_meta_certificate",
            lambda *a, **kw: [
                {"telemetry": {"target_min_log10": 35, "target_max_log10": 37}}
            ],
        )
        args_meta = verifier_cli.parse_args(
            ["--cert", str(meta_cert), "--proof-tree", pt_path]
        )
        with pytest.raises(cli_util.CLIInputError) as exc_meta:
            verifier_cli._execute_verify_cli(
                args_meta, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_meta.value.error_code == "proof_tree_bound_mismatch"
        assert "10^37" in exc_meta.value.message

        # 2b) Meta mode with missing target_max_log10 fails closed
        monkeypatch.setattr(verify_cert, "verify_meta_certificate", lambda *a, **kw: [])
        with pytest.raises(cli_util.CLIInputError) as exc_missing:
            verifier_cli._execute_verify_cli(
                args_meta, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_missing.value.error_code == "proof_tree_missing_target_bound"
        assert exc_missing.value.exit_code == cli_util.EXIT_CONFIG_ERROR

        # 3) Aggregate mode
        monkeypatch.chdir(tmp_path)
        n1 = tmp_path / "n1.json"
        n2 = tmp_path / "n2.json"
        n1.write_text("{}", encoding="utf-8")
        n2.write_text("{}", encoding="utf-8")

        def _node_cert(path, *a, **kw):
            return {
                "manifest_hash": "mhash",
                "signature": "sig",
                "telemetry": {
                    "target_min_log10": 35 if path == str(n1) else 37,
                    "target_max_log10": 37 if path == str(n1) else 39,
                    "sieve_limit": 0,
                    "max_exponent": 0,
                    "total_branches_searched": 1,
                    "abundance_pruned": 0,
                    "raycast_pruned": 0,
                    "phase2_execution_time_ms": 1,
                    "total_execution_time_ms": 1,
                    "math_interruptions": 0,
                    "bounds_exceeded": False,
                },
            }

        monkeypatch.setattr(verify_cert, "verify_certificate", _node_cert)
        args_agg = verifier_cli.parse_args(
            ["--cert", str(n1), str(n2), "--proof-tree", pt_path]
        )
        with pytest.raises(cli_util.CLIInputError) as exc_agg:
            verifier_cli._execute_verify_cli(
                args_agg, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_agg.value.error_code == "proof_tree_bound_mismatch"
        assert "10^39" in exc_agg.value.message

    def test_combined_cli_override_and_leaf_binding_conflicts_fail_closed(
        self, tmp_path, monkeypatch
    ):
        import cli_util
        import verify_cert
        from verifier_lib import cli as verifier_cli

        monkeypatch.setattr(
            verify_cert,
            "build_verified_manifest_context",
            lambda *a, **kw: mock.MagicMock(manifest_hash="mhash"),
        )
        monkeypatch.setattr(
            verify_cert, "verify_telemetry_paths", lambda *a, **kw: None
        )
        monkeypatch.setattr(
            verify_cert, "audit_verified_certificates", lambda *a, **kw: None
        )
        monkeypatch.setattr(verify_cert, "check_continuity", lambda *a, **kw: None)
        monkeypatch.setattr(
            cert_util, "verify_meta_certificate_envelope", lambda *a, **kw: None
        )

        single_cert = tmp_path / "single.json"
        single_cert.write_text("{}", encoding="utf-8")

        # 1) --proof-tree overriding embedded proof_tree_path -> EXIT_CONFIG_ERROR
        monkeypatch.setattr(
            verify_cert,
            "verify_certificate",
            lambda *a, **kw: {
                "telemetry": {"target_min_log10": 35, "target_max_log10": 37},
                "proof_tree_path": str(tmp_path / "embedded.json"),
            },
        )
        args_override = verifier_cli.parse_args(
            [
                "--cert",
                str(single_cert),
                "--proof-tree",
                str(tmp_path / "cli_override.json"),
            ]
        )
        with pytest.raises(cli_util.CLIInputError) as exc_override:
            verifier_cli._execute_verify_cli(
                args_override, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_override.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert "override" in exc_override.value.message

        # 2) --proof-tree combined with signed bundle_manifest_sha256 -> EXIT_CONFIG_ERROR
        monkeypatch.setattr(
            verify_cert,
            "verify_certificate",
            lambda *a, **kw: {
                "telemetry": {"target_min_log10": 35, "target_max_log10": 37},
                "bundle_manifest_sha256": "d" * 64,
            },
        )
        with pytest.raises(cli_util.CLIInputError) as exc_bm_conflict:
            verifier_cli._execute_verify_cli(
                args_override, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_bm_conflict.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert "bundle_manifest_sha256" in exc_bm_conflict.value.message

        # 3) --proof-tree-bundle combined with signed proof_tree_sha256 -> EXIT_CONFIG_ERROR
        monkeypatch.setattr(
            verify_cert,
            "verify_certificate",
            lambda *a, **kw: {
                "telemetry": {"target_min_log10": 35, "target_max_log10": 37},
                "proof_tree_sha256": "e" * 64,
            },
        )
        args_bundle = verifier_cli.parse_args(
            [
                "--cert",
                str(single_cert),
                "--proof-tree-bundle",
                str(tmp_path / "bundle_dir"),
            ]
        )
        with pytest.raises(cli_util.CLIInputError) as exc_pt_conflict:
            verifier_cli._execute_verify_cli(
                args_bundle, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_pt_conflict.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert "proof_tree_sha256" in exc_pt_conflict.value.message

        # 4) Signed proof_tree_sha256 without --proof-tree -> EXIT_CONFIG_ERROR
        args_no_pt = verifier_cli.parse_args(["--cert", str(single_cert)])
        with pytest.raises(cli_util.CLIInputError) as exc_missing_pt:
            verifier_cli._execute_verify_cli(
                args_no_pt, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_missing_pt.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert exc_missing_pt.value.error_code == "proof_tree_missing_artifact"

        # 5) Aggregate mode: conflicting leaf proof_tree_sha256 fails closed
        monkeypatch.chdir(tmp_path)
        n1 = tmp_path / "c1.json"
        n2 = tmp_path / "c2.json"
        n1.write_text("{}", encoding="utf-8")
        n2.write_text("{}", encoding="utf-8")

        def _conflicting_leaf(path, *a, **kw):
            return {
                "manifest_hash": "mhash",
                "signature": "sig",
                "proof_tree_sha256": ("1" * 64) if path == str(n1) else ("2" * 64),
                "telemetry": {
                    "target_min_log10": 35 if path == str(n1) else 37,
                    "target_max_log10": 37 if path == str(n1) else 39,
                    "sieve_limit": 0,
                    "max_exponent": 0,
                    "total_branches_searched": 1,
                    "abundance_pruned": 0,
                    "raycast_pruned": 0,
                    "phase2_execution_time_ms": 1,
                    "total_execution_time_ms": 1,
                    "math_interruptions": 0,
                    "bounds_exceeded": False,
                },
            }

        monkeypatch.setattr(verify_cert, "verify_certificate", _conflicting_leaf)
        args_agg = verifier_cli.parse_args(["--cert", str(n1), str(n2)])
        with pytest.raises(cli_util.CLIInputError) as exc_leaf_conflict:
            verifier_cli._execute_verify_cli(
                args_agg, {"mode": "single_certificate", "summary": {}}
            )
        assert exc_leaf_conflict.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert exc_leaf_conflict.value.error_code == "proof_tree_conflicting_binding"

    def test_combined_signed_proof_tree_digest_end_to_end_and_tamper_rejected(
        self, tmp_path
    ):
        from verify_cert import find_lean_validator

        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        tree_file = tmp_path / "tree_8.json"
        tree_bytes = json.dumps(self._valid_small_tree()).encode("utf-8")
        tree_file.write_bytes(tree_bytes)
        tree_sha = hashlib.sha256(tree_bytes).hexdigest()

        trace_file = tmp_path / "trace.jsonl"
        trace_file.write_bytes(b"")
        trace_sha = hashlib.sha256(b"").hexdigest()

        manifest = make_manifest()
        cert = build_cert(
            manifest_hash="0" * 64,
            target_min_log10=0,
            target_max_log10=0,
        )
        cert["telemetry"]["trace_hash"] = trace_sha
        cert["proof_tree_sha256"] = tree_sha
        cert["telemetry"]["proof_tree_sha256"] = tree_sha
        cert_path, manifest_path = write_files(manifest, cert)

        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]

        # Valid signed cert + matching proof tree (bound=8 >= 10^0=1) passes
        ok_proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                cert_path,
                "--manifest",
                manifest_path,
                "--trace",
                str(trace_file),
                "--proof-tree",
                str(tree_file),
                "--allow-logic-mismatch",
                "--allow-truncated-bounds",
            ],
            capture_output=True,
            text=True,
            env=env,
        )
        assert ok_proc.returncode == 0, (
            f"Expected pass, got rc={ok_proc.returncode}\n"
            f"stdout:\n{ok_proc.stdout}\nstderr:\n{ok_proc.stderr}"
        )

        # Tampering the proof-tree file after signing fails closed
        tree_file.write_bytes(tree_bytes + b" ")
        tamper_proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                cert_path,
                "--manifest",
                manifest_path,
                "--trace",
                str(trace_file),
                "--proof-tree",
                str(tree_file),
                "--allow-logic-mismatch",
                "--allow-truncated-bounds",
            ],
            capture_output=True,
            text=True,
            env=env,
        )
        assert tamper_proc.returncode != 0
        assert "SHA-256 mismatch" in (tamper_proc.stdout + tamper_proc.stderr)
