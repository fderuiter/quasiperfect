"""
Standalone tests for Lean 4 proof-tree certificate verification via verify_cert.py.

These tests do not require `cryptography` or Ed25519 signing: they exercise
the formally verified Lean 4 proof-tree checker (`validator --proof-tree`)
end-to-end through `verify_cert.py --proof-tree`.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
import types
from pathlib import Path

import pytest

import cli_util
import verify_cert
from verify_cert import (
    _build_validator_env,
    find_lean_validator,
    verify_proof_tree_bundle,
    verify_proof_tree_file,
)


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
        assert expected_fragment in combined, (
            f"Expected '{expected_fragment}' in:\n{combined}"
        )

    @staticmethod
    def _p17_mod8_exp_bound_tree(target_e: int) -> dict:
        """Build a minimal proof tree placing mod8_exp_bound(17, target_e) at exact_vals=[(17, target_e)]."""
        leaf_target = {"node": "leaf", "reason": {"kind": "target_bound"}}
        leaf_mod8 = {
            "node": "leaf",
            "reason": {"kind": "mod8_exp_bound", "p": 17, "e": target_e},
        }
        subtree: dict = leaf_target
        for e in range(target_e, 0, -1):
            subtree = {
                "node": "split_prime_power",
                "p": 17,
                "e": e,
                "not_div": _valid_small_tree()["tree"] if e == 1 else leaf_target,
                "exact": leaf_mod8 if e == target_e else leaf_target,
                "higher": subtree,
            }
        return {"bound": "8", "tree": subtree}

    @pytest.mark.parametrize("e", [2, 3])
    def test_mod8_exp_bound_p17_invalid_exponents_accepted(self, tmp_path, e):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        cert_file = tmp_path / f"mod8_p17_e{e}_ok.json"
        cert_file.write_text(
            json.dumps(self._p17_mod8_exp_bound_tree(e)), encoding="utf-8"
        )

        proc = subprocess.run(
            [sys.executable, _verify_cert_script(), "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0, (
            f"Expected pass for p=17, e={e}, got rc={proc.returncode}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )

    @pytest.mark.parametrize("e", [1, 4])
    def test_mod8_exp_bound_p17_valid_exponents_rejected(self, tmp_path, e):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        cert_file = tmp_path / f"mod8_p17_e{e}_bad.json"
        cert_file.write_text(
            json.dumps(self._p17_mod8_exp_bound_tree(e)), encoding="utf-8"
        )

        proc = subprocess.run(
            [sys.executable, _verify_cert_script(), "--proof-tree", str(cert_file)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, f"Expected failure for p=17, e={e}"
        combined = proc.stdout + proc.stderr
        assert f"mod8_exp_bound(p=17, e={e})" in combined, (
            f"Expected 'mod8_exp_bound(p=17, e={e})' in:\n{combined}"
        )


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
        assert re.search(r"^\.PHONY:.*\bproof-tree\b", content, re.MULTILINE), (
            "Makefile .PHONY must include proof-tree"
        )
        assert re.search(r"^proof-tree:\s*all\s*##", content, re.MULTILINE), (
            "Makefile must define proof-tree target depending on all with help text"
        )
        assert "CARGO_TARGET_DIR" in content
        assert "--emit-proof-tree" in content
        assert "verify_cert.py --proof-tree" in content

    def test_readme_documents_proof_tree_quickstart(self):
        readme_path = self._project_root().parent / "README.md"
        content = readme_path.read_text(encoding="utf-8")

        assert '<a href="#quick-start">Quick Start</a>' in content
        assert "## Quick Start" in content
        assert "make reference-proof-tree" in content
        assert "make proof-tree" in content
        assert "make proof-tree-bundle" in content
        assert "--emit-proof-tree" in content
        assert "verify_cert.py" in content
        assert "ualbf-project/TCB.md" in content
        assert content.index("## Quick Start") < content.index("## Architecture")


def _run_validator(
    args: list[str], cwd: str | None = None, input_text: str | None = None
) -> subprocess.CompletedProcess[str]:
    validator_bin = find_lean_validator()
    if not validator_bin:
        pytest.skip("Compiled Lean 4 validator binary not built")
    base_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    env = _build_validator_env(base_dir)
    return subprocess.run(
        [validator_bin, *args],
        cwd=cwd,
        env=env,
        input=input_text,
        capture_output=True,
        text=True,
    )


class TestValidatorCLIDirect:
    @pytest.mark.parametrize("flag", ["--help", "-h"])
    def test_help_flags_print_usage_to_stdout(self, flag):
        proc = _run_validator([flag])
        assert proc.returncode == 0
        assert "Usage:" in proc.stdout
        assert "--proof-tree" in proc.stdout
        assert "--version" in proc.stdout
        assert proc.stderr == ""

    def test_version_flag_prints_version_to_stdout(self):
        proc = _run_validator(["--version"])
        assert proc.returncode == 0
        assert proc.stdout.strip().startswith("validator ")
        assert proc.stderr == ""

    def test_unknown_flag_rejected_without_loading_manifest(self, tmp_path):
        proc = _run_validator(["--unknown-flag"], cwd=str(tmp_path))
        assert proc.returncode == 1
        assert proc.stdout == ""
        assert "Unknown option '--unknown-flag'" in proc.stderr
        assert "Usage:" in proc.stderr
        assert (
            "manifest" not in proc.stderr.lower()
            or "proof_manifest.json" in proc.stderr
        )
        assert "Could not find manifest" not in proc.stderr

    def test_bare_proof_tree_flag_rejected(self, tmp_path):
        proc = _run_validator(["--proof-tree"], cwd=str(tmp_path))
        assert proc.returncode == 1
        assert proc.stdout == ""
        assert "Missing file path after '--proof-tree'" in proc.stderr
        assert "Usage:" in proc.stderr

    def test_proof_tree_extra_args_rejected(self, tmp_path):
        proc = _run_validator(
            ["--proof-tree", "a.json", "extra.json"], cwd=str(tmp_path)
        )
        assert proc.returncode == 1
        assert proc.stdout == ""
        assert "Unexpected extra arguments" in proc.stderr
        assert "Usage:" in proc.stderr

    def test_proof_tree_directory_rejected_cleanly(self, tmp_path):
        proc = _run_validator(["--proof-tree", str(tmp_path)])
        assert proc.returncode == 1
        assert "is a directory, not a file" in proc.stderr
        assert "uncaught" not in proc.stderr.lower()

    @pytest.mark.parametrize(
        "rule_name,reason_obj,expected_label",
        [
            ("target_bound", {"kind": "target_bound"}, "forced divisor"),
            ("touchard_mod24", {"kind": "touchard_mod24"}, "prefix divisor sum"),
            (
                "prasad_sunitha",
                {"kind": "prasad_sunitha", "prime_limit": 5, "components": []},
                "prime limit",
            ),
            ("suffix_congruence", {"kind": "suffix_congruence"}, "prefix product N_L"),
            ("direct_check", {"kind": "direct_check"}, "prefix product N_L"),
        ],
    )
    def test_rejection_diagnostics_use_plain_domain_labels_on_stderr(
        self, tmp_path, rule_name, reason_obj, expected_label
    ):
        cert_file = tmp_path / f"reject_{rule_name}.json"
        cert_file.write_text(
            json.dumps(
                {"bound": "100", "tree": {"node": "leaf", "reason": reason_obj}}
            ),
            encoding="utf-8",
        )
        proc = _run_validator(["--proof-tree", str(cert_file)])
        assert proc.returncode == 1
        assert "root:" in proc.stderr
        assert rule_name in proc.stderr
        assert expected_label in proc.stderr
        combined = proc.stdout + proc.stderr
        for internal_ident in ("forcedDiv", "sigmaPrefix", "fixedSuffix", "prefixProd"):
            assert internal_ident not in combined


class TestVerifyProofTreeWrapper:
    def test_missing_file_raises_cli_input_error(self, tmp_path):
        missing = str(tmp_path / "does_not_exist.json")
        with pytest.raises(cli_util.CLIInputError, match="not found"):
            verify_proof_tree_file(missing)

    def test_directory_path_rejected_in_wrapper_and_cli(self, tmp_path):
        with pytest.raises(cli_util.CLIInputError, match="is a directory, not a file"):
            verify_proof_tree_file(str(tmp_path))

        proc = subprocess.run(
            [sys.executable, _verify_cert_script(), "--proof-tree", str(tmp_path)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 1
        assert "is a directory, not a file" in proc.stderr
        assert "Traceback" not in proc.stderr

    def test_missing_binary_hint_matches_makefile(self, tmp_path):
        cert_file = tmp_path / "tree.json"
        cert_file.write_text(json.dumps(_valid_small_tree()), encoding="utf-8")
        missing_bin = str(tmp_path / "missing_validator")

        with pytest.raises(cli_util.CLIInputError) as exc_info:
            verify_proof_tree_file(str(cert_file), validator_bin=missing_bin)
        assert exc_info.value.hint is not None
        assert "cd ualbf-project && make lean" in exc_info.value.hint

        proc = subprocess.run(
            [
                sys.executable,
                _verify_cert_script(),
                "--proof-tree",
                str(cert_file),
                "--validator-bin",
                missing_bin,
            ],
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 1
        assert "cd ualbf-project && make lean" in proc.stderr
        assert "Traceback" not in proc.stderr

    def test_subprocess_timeout_raises_cli_input_error(self, tmp_path, monkeypatch):
        cert_file = tmp_path / "tree.json"
        cert_file.write_text(json.dumps(_valid_small_tree()), encoding="utf-8")
        fake_bin = tmp_path / "validator"
        fake_bin.write_text("#!/bin/sh\n", encoding="utf-8")

        def _raise_timeout(*args, **kwargs):
            raise subprocess.TimeoutExpired(
                cmd=args[0], timeout=kwargs.get("timeout", 5)
            )

        monkeypatch.setattr(verify_cert.subprocess, "run", _raise_timeout)
        with pytest.raises(cli_util.CLIInputError, match="timed out after 5s"):
            verify_proof_tree_file(
                str(cert_file), validator_bin=str(fake_bin), timeout=5
            )

    def test_subprocess_oserror_raises_cli_input_error(self, tmp_path, monkeypatch):
        cert_file = tmp_path / "tree.json"
        cert_file.write_text(json.dumps(_valid_small_tree()), encoding="utf-8")
        fake_bin = tmp_path / "validator"
        fake_bin.write_text("#!/bin/sh\n", encoding="utf-8")

        def _raise_oserror(*args, **kwargs):
            raise OSError("Permission denied")

        monkeypatch.setattr(verify_cert.subprocess, "run", _raise_oserror)
        with pytest.raises(
            cli_util.CLIInputError, match="Failed to execute Lean 4 validator"
        ):
            verify_proof_tree_file(str(cert_file), validator_bin=str(fake_bin))

    def test_nonzero_exit_forwards_stderr_and_raises(
        self, tmp_path, monkeypatch, capsys
    ):
        cert_file = tmp_path / "tree.json"
        cert_file.write_text(json.dumps(_valid_small_tree()), encoding="utf-8")
        fake_bin = tmp_path / "validator"
        fake_bin.write_text("#!/bin/sh\n", encoding="utf-8")

        def _return_failure(*args, **kwargs):
            return subprocess.CompletedProcess(
                args=args[0],
                returncode=1,
                stdout="--- Formally Verified Lean 4 Proof-Tree Certificate Checker ---\n",
                stderr="ERROR: root: target_bound failed\n",
            )

        monkeypatch.setattr(verify_cert.subprocess, "run", _return_failure)
        with pytest.raises(cli_util.CLIInputError, match="rejected"):
            verify_proof_tree_file(str(cert_file), validator_bin=str(fake_bin))
        captured = capsys.readouterr()
        assert "ERROR: root: target_bound failed" in captured.err


class TestProofTreeWrapperCertificateModes:
    def test_meta_certificate_runs_proof_tree_check(self, tmp_path, monkeypatch):
        meta_file = tmp_path / "meta_cert.json"
        meta_file.write_text(json.dumps({"node_certificates": []}), encoding="utf-8")
        tree_file = tmp_path / "tree.json"
        tree_file.write_text(json.dumps(_valid_small_tree()), encoding="utf-8")

        called: list[tuple[str, dict]] = []

        monkeypatch.setattr(
            verify_cert,
            "verify_meta_certificate",
            lambda *a, **k: [
                {"telemetry": {"target_min_log10": 35, "target_max_log10": 37}}
            ],
        )
        monkeypatch.setattr(
            verify_cert, "audit_verified_certificates", lambda *a, **k: None
        )

        def _fake_verify_proof_tree(path, **kwargs):
            called.append((path, kwargs))
            raise cli_util.CLIInputError("ERROR: invalid proof tree")

        monkeypatch.setattr(
            verify_cert, "verify_proof_tree_file", _fake_verify_proof_tree
        )
        monkeypatch.setattr(
            sys,
            "argv",
            [
                "verify_cert.py",
                "--cert",
                str(meta_file),
                "--proof-tree",
                str(tree_file),
            ],
        )

        with pytest.raises(cli_util.CLIInputError, match="invalid proof tree"):
            verify_cert.main()
        assert called == [
            (str(tree_file), {"validator_bin": None, "min_bound": 10**37})
        ]

    def test_multi_certificate_runs_proof_tree_check(self, tmp_path, monkeypatch):
        cert1 = tmp_path / "cert1.json"
        cert2 = tmp_path / "cert2.json"
        cert1.write_text("{}", encoding="utf-8")
        cert2.write_text("{}", encoding="utf-8")
        tree_file = tmp_path / "tree.json"
        tree_file.write_text(json.dumps(_valid_small_tree()), encoding="utf-8")

        def _fake_cert(min_log: int, max_log: int) -> dict:
            return {
                "manifest_hash": "a" * 64,
                "signature": "b" * 128,
                "telemetry": {
                    "target_min_log10": min_log,
                    "target_max_log10": max_log,
                    "total_branches_searched": 1,
                    "abundance_pruned": 0,
                    "raycast_pruned": 0,
                    "phase2_execution_time_ms": 1,
                    "total_execution_time_ms": 2,
                    "math_interruptions": 0,
                    "bounds_exceeded": False,
                    "sieve_limit": 0,
                    "max_exponent": 0,
                },
            }

        certs_iter = iter([_fake_cert(35, 36), _fake_cert(36, 37)])
        called: list[tuple[str, dict]] = []

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(
            verify_cert,
            "build_verified_manifest_context",
            lambda *a, **k: types.SimpleNamespace(manifest_hash="a" * 64),
        )
        monkeypatch.setattr(
            verify_cert, "verify_certificate", lambda *a, **k: next(certs_iter)
        )
        monkeypatch.setattr(verify_cert, "check_continuity", lambda *a, **k: None)
        monkeypatch.setattr(verify_cert, "verify_telemetry_paths", lambda *a, **k: None)
        monkeypatch.setattr(
            verify_cert, "audit_verified_certificates", lambda *a, **k: None
        )

        def _fake_verify_proof_tree(path, **kwargs):
            called.append((path, kwargs))
            raise cli_util.CLIInputError("ERROR: invalid proof tree")

        monkeypatch.setattr(
            verify_cert, "verify_proof_tree_file", _fake_verify_proof_tree
        )
        monkeypatch.setattr(
            sys,
            "argv",
            [
                "verify_cert.py",
                "--cert",
                str(cert1),
                str(cert2),
                "--proof-tree",
                str(tree_file),
            ],
        )

        with pytest.raises(cli_util.CLIInputError, match="invalid proof tree"):
            verify_cert.main()
        assert called == [
            (str(tree_file), {"validator_bin": None, "min_bound": 10**37})
        ]


def _write_valid_sharded_bundle(bundle_dir: Path) -> Path:
    """Create a minimal valid 2-shard proof-tree bundle for N <= 100."""
    shards_dir = bundle_dir / "shards"
    shards_dir.mkdir(parents=True, exist_ok=True)

    root_payload = {
        "bound": "100",
        "tree": {
            "node": "split_prime_power",
            "p": 3,
            "e": 1,
            "not_div": {"node": "shard_ref", "shard_id": "shard_000000"},
            "exact": {"node": "shard_ref", "shard_id": "shard_000001"},
            "higher": {
                "node": "leaf",
                "reason": {"kind": "abundancy_tail_bound", "k_max": 0},
            },
        },
    }
    root_bytes = (json.dumps(root_payload, indent=2) + "\n").encode("utf-8")
    (bundle_dir / "root.json").write_bytes(root_bytes)
    root_sha = hashlib.sha256(root_bytes).hexdigest()

    ctx0 = {
        "exact_vals": [],
        "prefix_prod": "1",
        "sigma_prefix": "1",
        "excluded": [3],
        "higher_divs": [],
        "min_prime": 5,
        "fixed_suffix": None,
    }
    shard0_payload = {
        "shard_id": "shard_000000",
        "bound": "100",
        "ctx": ctx0,
        "tree": {
            "node": "leaf",
            "reason": {"kind": "abundancy_tail_bound", "k_max": 1},
        },
    }
    shard0_bytes = (json.dumps(shard0_payload, indent=2) + "\n").encode("utf-8")
    (shards_dir / "shard_000000.json").write_bytes(shard0_bytes)
    shard0_sha = hashlib.sha256(shard0_bytes).hexdigest()

    ctx1 = {
        "exact_vals": [[3, 1]],
        "prefix_prod": "9",
        "sigma_prefix": "13",
        "excluded": [],
        "higher_divs": [],
        "min_prime": 5,
        "fixed_suffix": None,
    }
    shard1_payload = {
        "shard_id": "shard_000001",
        "bound": "100",
        "ctx": ctx1,
        "tree": {
            "node": "leaf",
            "reason": {"kind": "abundancy_tail_bound", "k_max": 0},
        },
    }
    shard1_bytes = (json.dumps(shard1_payload, indent=2) + "\n").encode("utf-8")
    (shards_dir / "shard_000001.json").write_bytes(shard1_bytes)
    shard1_sha = hashlib.sha256(shard1_bytes).hexdigest()

    manifest_payload = {
        "bound": "100",
        "root_file": "root.json",
        "root_sha256": root_sha,
        "shards": [
            {
                "shard_id": "shard_000000",
                "file": "shards/shard_000000.json",
                "sha256": shard0_sha,
                "expected_ctx": ctx0,
            },
            {
                "shard_id": "shard_000001",
                "file": "shards/shard_000001.json",
                "sha256": shard1_sha,
                "expected_ctx": ctx1,
            },
        ],
    }
    manifest_path = bundle_dir / "bundle_manifest.json"
    manifest_path.write_text(
        json.dumps(manifest_payload, indent=2) + "\n", encoding="utf-8"
    )
    return manifest_path


class TestShardedProofTreeBundleVerification:
    def test_sharded_bundle_fresh_resume_and_json_cli(self, tmp_path):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        bundle_dir = tmp_path / "bundle_100"
        manifest_path = _write_valid_sharded_bundle(bundle_dir)
        ckpt_path = tmp_path / "verify_ckpt.json"

        # 1. Fresh parallel verification with checkpointing
        summary1 = verify_proof_tree_bundle(
            str(bundle_dir),
            workers=2,
            checkpoint_path=str(ckpt_path),
        )
        assert summary1["bound"] == "100"
        assert summary1["total_shards"] == 2
        assert summary1["newly_verified_shards"] == 2
        assert summary1["resumed_shards"] == 0
        assert ckpt_path.is_file()

        # 2. Resumed verification skips already-verified shards with matching on-disk SHA-256
        summary2 = verify_proof_tree_bundle(
            str(manifest_path),
            workers=2,
            checkpoint_path=str(ckpt_path),
        )
        assert summary2["total_shards"] == 2
        assert summary2["resumed_shards"] == 2
        assert summary2["newly_verified_shards"] == 0

        # 3. CLI --proof-tree-bundle --json returns structured envelope
        proc = subprocess.run(
            [
                sys.executable,
                _verify_cert_script(),
                "--proof-tree-bundle",
                str(bundle_dir),
                "--workers",
                "2",
                "--checkpoint",
                str(ckpt_path),
                "--json",
            ],
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0, f"stderr:\n{proc.stderr}\nstdout:\n{proc.stdout}"
        envelope = json.loads(proc.stdout)
        assert envelope["status"] == "ok"
        assert envelope["mode"] == "proof_tree_bundle"
        assert envelope["summary"]["bundle"]["total_shards"] == 2
        assert envelope["summary"]["bundle"]["resumed_shards"] == 2

    def test_sharded_bundle_tampered_shard_rejected_even_with_checkpoint(
        self, tmp_path
    ):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        bundle_dir = tmp_path / "bundle_tamper"
        _write_valid_sharded_bundle(bundle_dir)
        ckpt_path = tmp_path / "tamper_ckpt.json"

        verify_proof_tree_bundle(
            str(bundle_dir),
            workers=2,
            checkpoint_path=str(ckpt_path),
        )

        # Tamper with shard_000001 on disk after checkpoint was written
        shard1_path = bundle_dir / "shards" / "shard_000001.json"
        shard1_path.write_text(
            shard1_path.read_text(encoding="utf-8") + " ",
            encoding="utf-8",
        )

        # Resume MUST detect the on-disk SHA-256 mismatch and fail closed via Lean 4 validator
        with pytest.raises(cli_util.CLIInputError) as exc_info:
            verify_proof_tree_bundle(
                str(bundle_dir),
                workers=2,
                checkpoint_path=str(ckpt_path),
            )
        assert exc_info.value.error_code == "proof_tree_shard_rejected"

    def test_sharded_bundle_tampered_root_rejected(self, tmp_path):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        bundle_dir = tmp_path / "bundle_root_tamper"
        _write_valid_sharded_bundle(bundle_dir)
        root_path = bundle_dir / "root.json"
        root_path.write_text(
            root_path.read_text(encoding="utf-8") + " ",
            encoding="utf-8",
        )

        with pytest.raises(cli_util.CLIInputError) as exc_info:
            verify_proof_tree_bundle(str(bundle_dir), workers=2)
        assert exc_info.value.error_code == "proof_tree_skeleton_rejected"

    def test_validator_cli_digest_pinning_and_min_bound_all_modes(self, tmp_path):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        # 1) Standalone --proof-tree with --expected-sha256 and --min-bound
        tree_file = tmp_path / "tree_8.json"
        tree_bytes = json.dumps(_valid_small_tree()).encode("utf-8")
        tree_file.write_bytes(tree_bytes)
        tree_sha = hashlib.sha256(tree_bytes).hexdigest()

        ok_pt = _run_validator(
            [
                "--proof-tree",
                str(tree_file),
                "--expected-sha256",
                tree_sha,
                "--min-bound",
                "8",
            ]
        )
        assert ok_pt.returncode == 0, ok_pt.stderr
        assert f"sha256={tree_sha}" in ok_pt.stdout

        bad_pt_sha = _run_validator(
            ["--proof-tree", str(tree_file), "--expected-sha256", "0" * 64]
        )
        assert bad_pt_sha.returncode != 0
        assert "SHA-256 mismatch" in bad_pt_sha.stderr

        bad_pt_bound = _run_validator(
            ["--proof-tree", str(tree_file), "--min-bound", "9"]
        )
        assert bad_pt_bound.returncode != 0
        assert "below required minimum bound" in bad_pt_bound.stderr

        # 2) Bundle modes (--proof-tree-bundle, --proof-tree-skeleton, --proof-tree-shard, --proof-tree-shards-batch)
        bundle_dir = tmp_path / "bundle_pinned"
        manifest_path = _write_valid_sharded_bundle(bundle_dir)
        manifest_sha = hashlib.sha256(manifest_path.read_bytes()).hexdigest()

        for mode_args in (
            ["--proof-tree-bundle", str(manifest_path)],
            ["--proof-tree-skeleton", str(manifest_path)],
            ["--proof-tree-shard", str(manifest_path), "shard_000000"],
        ):
            ok_proc = _run_validator(
                mode_args
                + ["--expected-manifest-sha256", manifest_sha, "--min-bound", "100"]
            )
            assert ok_proc.returncode == 0, f"{mode_args}: {ok_proc.stderr}"

            bad_sha_proc = _run_validator(
                mode_args + ["--expected-manifest-sha256", "f" * 64]
            )
            assert bad_sha_proc.returncode != 0
            assert "SHA-256 mismatch" in bad_sha_proc.stderr

            bad_bound_proc = _run_validator(mode_args + ["--min-bound", "101"])
            assert bad_bound_proc.returncode != 0
            assert "below required minimum bound" in bad_bound_proc.stderr

        # Batch mode with matching and mismatched digest / min-bound
        ok_batch = _run_validator(
            [
                "--proof-tree-shards-batch",
                str(manifest_path),
                "--expected-manifest-sha256",
                manifest_sha,
                "--min-bound",
                "100",
            ],
            input_text="shard_000000\n",
        )
        assert ok_batch.returncode == 0, ok_batch.stderr
        assert json.loads(ok_batch.stdout.strip())["ok"] is True

        bad_batch_sha = _run_validator(
            [
                "--proof-tree-shards-batch",
                str(manifest_path),
                "--expected-manifest-sha256",
                "f" * 64,
            ],
            input_text="shard_000000\n",
        )
        assert bad_batch_sha.returncode != 0
        assert "SHA-256 mismatch" in bad_batch_sha.stderr

        bad_batch_bound = _run_validator(
            [
                "--proof-tree-shards-batch",
                str(manifest_path),
                "--min-bound",
                "101",
            ],
            input_text="shard_000000\n",
        )
        assert bad_batch_bound.returncode != 0
        assert "below required minimum bound" in bad_batch_bound.stderr

    def test_verify_proof_tree_bundle_swapped_manifest_between_skeleton_and_batch_fails(
        self, tmp_path, monkeypatch
    ):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        bundle_dir = tmp_path / "bundle_toctou"
        manifest_path = _write_valid_sharded_bundle(bundle_dir)
        real_popen = subprocess.Popen

        def _swap_manifest_then_popen(cmd, *args, **kwargs):
            # Swap bundle_manifest.json right after skeleton succeeded and before batch worker starts
            if "--proof-tree-shards-batch" in cmd:
                manifest_path.write_text(
                    manifest_path.read_text(encoding="utf-8") + " ",
                    encoding="utf-8",
                )
            return real_popen(cmd, *args, **kwargs)

        monkeypatch.setattr(verify_cert.subprocess, "Popen", _swap_manifest_then_popen)
        with pytest.raises(cli_util.CLIInputError) as exc_info:
            verify_proof_tree_bundle(str(bundle_dir), workers=1)
        assert exc_info.value.error_code == "proof_tree_shard_rejected"

    def test_verify_proof_tree_file_and_bundle_digest_and_bound_guards(self, tmp_path):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        tree_file = tmp_path / "tree_8.json"
        tree_bytes = json.dumps(_valid_small_tree()).encode("utf-8")
        tree_file.write_bytes(tree_bytes)
        tree_sha = hashlib.sha256(tree_bytes).hexdigest()

        res = verify_proof_tree_file(
            str(tree_file), expected_sha256=tree_sha, min_bound=8
        )
        assert res["bound"] == "8"
        assert res["sha256"] == tree_sha

        with pytest.raises(cli_util.CLIInputError) as bad_sha:
            verify_proof_tree_file(str(tree_file), expected_sha256="0" * 64)
        assert bad_sha.value.error_code == "proof_tree_digest_mismatch"

        with pytest.raises(cli_util.CLIInputError) as bad_bound:
            verify_proof_tree_file(str(tree_file), min_bound=9)
        assert bad_bound.value.error_code == "proof_tree_rejected"

        bundle_dir = tmp_path / "bundle_guards"
        manifest_path = _write_valid_sharded_bundle(bundle_dir)
        manifest_sha = hashlib.sha256(manifest_path.read_bytes()).hexdigest()

        bundle_res = verify_proof_tree_bundle(
            str(bundle_dir),
            workers=1,
            expected_manifest_sha256=manifest_sha,
            min_bound=100,
        )
        assert bundle_res["bound"] == "100"
        assert bundle_res["manifest_sha256"] == manifest_sha

        with pytest.raises(cli_util.CLIInputError) as bad_bm_sha:
            verify_proof_tree_bundle(
                str(bundle_dir), workers=1, expected_manifest_sha256="1" * 64
            )
        assert bad_bm_sha.value.error_code == "proof_tree_bundle_digest_mismatch"

        with pytest.raises(cli_util.CLIInputError) as bad_bm_bound:
            verify_proof_tree_bundle(str(bundle_dir), workers=1, min_bound=101)
        assert bad_bm_bound.value.error_code == "proof_tree_bound_mismatch"

    def test_monolithic_validator_rejects_shard_ref(self, tmp_path):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        bundle_dir = tmp_path / "bundle_mono"
        _write_valid_sharded_bundle(bundle_dir)
        # Passing root.json (which contains shard_ref) to monolithic --proof-tree must fail
        proc = _run_validator(["--proof-tree", str(bundle_dir / "root.json")])
        assert proc.returncode != 0
        assert "shard_ref" in (proc.stdout + proc.stderr)

    def test_shards_batch_mode_verifies_and_rejects_missing_tampered_and_invalid_utf8(
        self, tmp_path
    ):
        validator_bin = find_lean_validator()
        if not validator_bin:
            pytest.skip("Compiled Lean 4 validator binary not built")

        base_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        env = _build_validator_env(base_dir)

        bundle_dir = tmp_path / "bundle_batch"
        manifest_path = _write_valid_sharded_bundle(bundle_dir)

        # 1. Verify multiple shards in a single persistent process
        proc_ok = subprocess.run(
            [validator_bin, "--proof-tree-shards-batch", str(manifest_path)],
            input="shard_000000\nshard_000001\n",
            env=env,
            capture_output=True,
            text=True,
        )
        assert proc_ok.returncode == 0, f"stderr:\n{proc_ok.stderr}"
        lines = [json.loads(line) for line in proc_ok.stdout.splitlines() if line]
        assert [r["shard_id"] for r in lines] == ["shard_000000", "shard_000001"]
        assert all(r["ok"] is True for r in lines)

        # 2. Missing shard ID is rejected with ok=false and non-zero exit code
        proc_missing = subprocess.run(
            [validator_bin, "--proof-tree-shards-batch", str(manifest_path)],
            input="shard_000000\nshard_missing\n",
            env=env,
            capture_output=True,
            text=True,
        )
        assert proc_missing.returncode == 1
        missing_lines = [
            json.loads(line) for line in proc_missing.stdout.splitlines() if line
        ]
        assert missing_lines[0]["ok"] is True
        assert missing_lines[1]["ok"] is False
        assert "not found" in missing_lines[1]["error"]

        # 3. Invalid UTF-8 bytes in a shard (even with matching SHA-256) fail closed
        invalid_utf8 = b"\xff\xfe\xfd\x80"
        shard0_path = bundle_dir / "shards" / "shard_000000.json"
        shard0_path.write_bytes(invalid_utf8)
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["shards"][0]["sha256"] = hashlib.sha256(invalid_utf8).hexdigest()
        manifest_path.write_text(
            json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
        )

        proc_utf8_shard = subprocess.run(
            [validator_bin, "--proof-tree-shards-batch", str(manifest_path)],
            input="shard_000000\n",
            env=env,
            capture_output=True,
            text=True,
        )
        assert proc_utf8_shard.returncode == 1
        utf8_res = json.loads(proc_utf8_shard.stdout.strip())
        assert utf8_res["ok"] is False
        assert "Invalid UTF-8" in utf8_res["error"]

        # 4. Invalid UTF-8 bytes in root skeleton (even with matching SHA-256) fail closed
        root_path = bundle_dir / "root.json"
        root_path.write_bytes(invalid_utf8)
        manifest["root_sha256"] = hashlib.sha256(invalid_utf8).hexdigest()
        manifest_path.write_text(
            json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
        )

        proc_utf8_root = _run_validator(["--proof-tree-skeleton", str(manifest_path)])
        assert proc_utf8_root.returncode == 1
        assert "Invalid UTF-8" in proc_utf8_root.stderr

    def test_persistent_worker_count_and_legacy_and_journal_resume(
        self, tmp_path, monkeypatch
    ):
        if not find_lean_validator():
            pytest.skip("Compiled Lean 4 validator binary not built")

        bundle_dir = tmp_path / "bundle_workers"
        manifest_path = _write_valid_sharded_bundle(bundle_dir)
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest_sha = hashlib.sha256(manifest_path.read_bytes()).hexdigest()
        root_sha = manifest["root_sha256"]

        real_popen = subprocess.Popen
        spawned_cmds: list[list[str]] = []

        def _counting_popen(cmd, *args, **kwargs):
            cmd_list = list(cmd)
            if "--proof-tree-shards-batch" in cmd_list:
                spawned_cmds.append(cmd_list)
            return real_popen(cmd, *args, **kwargs)

        monkeypatch.setattr(verify_cert.subprocess, "Popen", _counting_popen)

        # 1. workers=1 spawns at most 1 batch worker for 2 pending shards
        ckpt_path = tmp_path / "workers_ckpt.json"
        summary1 = verify_proof_tree_bundle(
            str(bundle_dir), workers=1, checkpoint_path=str(ckpt_path)
        )
        assert summary1["newly_verified_shards"] == 2
        assert len(spawned_cmds) == 1
        assert "--proof-tree-shards-batch" in spawned_cmds[0]
        assert ckpt_path.is_file()
        assert not (tmp_path / "workers_ckpt.json.journal").exists()

        # 2. workers=4 with 2 pending shards spawns at most min(4, 2) = 2 workers
        spawned_cmds.clear()
        ckpt_path.unlink()
        summary2 = verify_proof_tree_bundle(
            str(bundle_dir), workers=4, checkpoint_path=str(ckpt_path)
        )
        assert summary2["newly_verified_shards"] == 2
        assert len(spawned_cmds) == 2

        # 3. Resume from legacy JSON checkpoint with 1 verified shard spawns 1 worker
        spawned_cmds.clear()
        legacy_ckpt = tmp_path / "legacy_ckpt.json"
        legacy_ckpt.write_text(
            json.dumps(
                {
                    "manifest_sha256": manifest_sha,
                    "root_sha256": root_sha,
                    "bound": "100",
                    "total_shards": 2,
                    "verified_shards": {
                        "shard_000000": manifest["shards"][0]["sha256"]
                    },
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
        summary_legacy = verify_proof_tree_bundle(
            str(bundle_dir), workers=4, checkpoint_path=str(legacy_ckpt)
        )
        assert summary_legacy["resumed_shards"] == 1
        assert summary_legacy["newly_verified_shards"] == 1
        assert len(spawned_cmds) == 1

        # 4. Resume from NDJSON journal with a truncated partial trailing line
        spawned_cmds.clear()
        journal_ckpt = tmp_path / "journal_ckpt.json"
        journal_file = tmp_path / "journal_ckpt.json.journal"
        journal_file.write_text(
            json.dumps(
                {
                    "type": "header",
                    "manifest_sha256": manifest_sha,
                    "root_sha256": root_sha,
                    "bound": "100",
                    "total_shards": 2,
                }
            )
            + "\n"
            + json.dumps(
                {
                    "type": "shard",
                    "shard_id": "shard_000000",
                    "sha256": manifest["shards"][0]["sha256"],
                }
            )
            + "\n"
            + '{"type":"shard","shard_id":"shard_000001","sha256":"truncated',
            encoding="utf-8",
        )
        summary_journal = verify_proof_tree_bundle(
            str(bundle_dir), workers=4, checkpoint_path=str(journal_ckpt)
        )
        assert summary_journal["resumed_shards"] == 1
        assert summary_journal["newly_verified_shards"] == 1
        assert len(spawned_cmds) == 1
        assert journal_ckpt.is_file()
        assert not journal_file.exists()
        compacted = json.loads(journal_ckpt.read_text(encoding="utf-8"))
        assert set(compacted["verified_shards"].keys()) == {
            "shard_000000",
            "shard_000001",
        }

    def test_streaming_shard_rejects_duplicate_keys_and_parameter_forgeries(
        self, tmp_path
    ):
        """Regression tests proving forged duplicate-key shards are rejected across all sharded modes."""
        validator_bin = find_lean_validator()
        if not validator_bin:
            pytest.skip("Compiled Lean 4 validator binary not built")

        base_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        env = _build_validator_env(base_dir)

        ctx_excluded_3 = (
            '{"exact_vals":[],"higher_divs":[],"excluded":[3],'
            '"prefix_prod":"1","sigma_prefix":"1","min_prime":1,"fixed_suffix":null}'
        )

        def _make_forged_bundle(case_name: str, raw_shard0_json: str) -> Path:
            bundle_dir = tmp_path / f"forged_{case_name}"
            manifest_path = _write_valid_sharded_bundle(bundle_dir)
            shard0_bytes = raw_shard0_json.encode("utf-8")
            (bundle_dir / "shards" / "shard_000000.json").write_bytes(shard0_bytes)
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            manifest["shards"][0]["sha256"] = hashlib.sha256(shard0_bytes).hexdigest()
            manifest_path.write_text(
                json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
            )
            return manifest_path

        def _wrap_shard0(tree_json: str) -> str:
            return (
                '{"shard_id":"shard_000000","bound":"100",'
                f'"ctx":{ctx_excluded_3},"tree":{tree_json}}}'
            )

        forged_cases: list[tuple[str, str]] = [
            # 1. Exact split_min_prime duplicate p_max overwrite PoC
            (
                "dup_pmax_split_min_prime",
                _wrap_shard0(
                    '{"node":"split_min_prime","p_max":1000000000000,'
                    '"no_more":{"node":"leaf","reason":{"kind":"direct_check"}},'
                    '"tail":{"node":"leaf","reason":{"kind":"target_bound"}},'
                    '"p_max":2,"children":[]}'
                ),
            ),
            # 2. branch_next_prime duplicate p_max overwrite
            (
                "dup_pmax_branch_next_prime",
                _wrap_shard0(
                    '{"node":"branch_next_prime","p_max":1000000000000,'
                    '"no_more":{"node":"leaf","reason":{"kind":"direct_check"}},'
                    '"tail":{"node":"leaf","reason":{"kind":"target_bound"}},'
                    '"p_max":2,"children":[]}'
                ),
            ),
            # 3. split_prime_power duplicate p
            (
                "dup_p_split_prime_power",
                _wrap_shard0(
                    '{"node":"split_prime_power","p":5,"e":1,'
                    '"not_div":{"node":"leaf","reason":{"kind":"abundancy_tail_bound","k":1}},'
                    '"exact":{"node":"leaf","reason":{"kind":"sieve_mod8","p":5,"e":1,"sigma":31}},'
                    '"higher":{"node":"leaf","reason":{"kind":"target_bound"}},'
                    '"p":7}'
                ),
            ),
            # 4. split_prime_power duplicate e
            (
                "dup_e_split_prime_power",
                _wrap_shard0(
                    '{"node":"split_prime_power","p":5,"e":1,'
                    '"not_div":{"node":"leaf","reason":{"kind":"abundancy_tail_bound","k":1}},'
                    '"exact":{"node":"leaf","reason":{"kind":"sieve_mod8","p":5,"e":1,"sigma":31}},'
                    '"higher":{"node":"leaf","reason":{"kind":"target_bound"}},'
                    '"e":2}'
                ),
            ),
            # 5. split_min_prime child duplicate p
            (
                "dup_child_p_min_prime",
                _wrap_shard0(
                    '{"node":"split_min_prime","p_max":5,'
                    '"no_more":{"node":"leaf","reason":{"kind":"direct_check"}},'
                    '"children":[{"p":5,'
                    '"tree":{"node":"leaf","reason":{"kind":"target_bound"}},"p":5}],'
                    '"tail":{"node":"leaf","reason":{"kind":"target_bound"}}}'
                ),
            ),
            # 6. split_bipartition child duplicate z
            (
                "dup_child_z_bipartition",
                _wrap_shard0(
                    '{"node":"split_bipartition","z_max":10,'
                    '"children":[{"z":1,'
                    '"tree":{"node":"leaf","reason":{"kind":"direct_check"}},"z":5}]}'
                ),
            ),
            # 7. ShardFile root duplicate shard_id / bound / ctx / tree
            (
                "dup_root_shard_id",
                '{"shard_id":"shard_000000","shard_id":"shard_000000","bound":"100",'
                f'"ctx":{ctx_excluded_3},'
                '"tree":{"node":"leaf","reason":{"kind":"target_bound"}}}',
            ),
            # 8. Non-canonical key order (child before p_max)
            (
                "noncanonical_tail_before_pmax",
                _wrap_shard0(
                    '{"node":"split_min_prime",'
                    '"no_more":{"node":"leaf","reason":{"kind":"direct_check"}},'
                    '"tail":{"node":"leaf","reason":{"kind":"target_bound"}},'
                    '"p_max":2,"children":[]}'
                ),
            ),
        ]

        for case_name, raw_json in forged_cases:
            manifest_path = _make_forged_bundle(case_name, raw_json)

            # Mode 1: --proof-tree-shard
            proc_shard = _run_validator(
                ["--proof-tree-shard", str(manifest_path), "shard_000000"]
            )
            assert proc_shard.returncode != 0, (
                f"--proof-tree-shard unexpectedly accepted forged case '{case_name}'"
            )

            # Mode 2: --proof-tree-shards-batch
            proc_batch = subprocess.run(
                [validator_bin, "--proof-tree-shards-batch", str(manifest_path)],
                input="shard_000000\n",
                env=env,
                capture_output=True,
                text=True,
            )
            assert proc_batch.returncode != 0, (
                f"--proof-tree-shards-batch unexpectedly accepted forged case '{case_name}'"
            )
            batch_res = json.loads(proc_batch.stdout.strip())
            assert batch_res["ok"] is False

            # Mode 3: --proof-tree-bundle
            proc_bundle = _run_validator(["--proof-tree-bundle", str(manifest_path)])
            assert proc_bundle.returncode != 0, (
                f"--proof-tree-bundle unexpectedly accepted forged case '{case_name}'"
            )

            # Mode 4: Python verifier_lib.proof_tree.verify_proof_tree_bundle
            with pytest.raises(cli_util.CLIInputError) as exc_info:
                verify_proof_tree_bundle(str(manifest_path.parent), workers=1)
            assert exc_info.value.error_code == "proof_tree_shard_rejected", (
                f"Expected proof_tree_shard_rejected for '{case_name}', got {exc_info.value.error_code}"
            )


class TestValidatorDiscovery:
    @staticmethod
    def _make_executable(path: Path) -> Path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        path.chmod(0o755)
        return path

    def test_prefers_local_lake_validator_over_env_and_path(
        self, tmp_path, monkeypatch
    ):
        base_dir = tmp_path / "proj"
        local_bin = self._make_executable(
            base_dir / "lean4-proofs" / ".lake" / "build" / "bin" / "validator"
        )
        env_bin = self._make_executable(tmp_path / "env_bin" / "validator")
        path_dir = tmp_path / "path_bin"
        self._make_executable(path_dir / "validator")

        monkeypatch.setenv("UALBF_VALIDATOR_BIN", str(env_bin))
        monkeypatch.setenv("PATH", str(path_dir))

        assert find_lean_validator(str(base_dir)) == str(local_bin)

    def test_falls_back_to_env_var_when_local_absent(self, tmp_path, monkeypatch):
        base_dir = tmp_path / "empty_proj"
        base_dir.mkdir()
        env_bin = self._make_executable(tmp_path / "custom" / "validator")
        path_dir = tmp_path / "path_bin"
        self._make_executable(path_dir / "validator")

        monkeypatch.setenv("UALBF_VALIDATOR_BIN", str(env_bin))
        monkeypatch.setenv("PATH", str(path_dir))

        assert find_lean_validator(str(base_dir)) == str(env_bin)

    def test_invalid_env_var_fails_closed_without_path_fallback(
        self, tmp_path, monkeypatch
    ):
        base_dir = tmp_path / "empty_proj"
        base_dir.mkdir()
        path_dir = tmp_path / "path_bin"
        self._make_executable(path_dir / "validator")

        monkeypatch.setenv("UALBF_VALIDATOR_BIN", str(tmp_path / "does_not_exist"))
        monkeypatch.setenv("PATH", str(path_dir))

        assert find_lean_validator(str(base_dir)) is None

    def test_non_executable_env_var_fails_closed(self, tmp_path, monkeypatch):
        base_dir = tmp_path / "empty_proj"
        base_dir.mkdir()
        non_exec = tmp_path / "validator_no_x"
        non_exec.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        non_exec.chmod(0o644)

        monkeypatch.setenv("UALBF_VALIDATOR_BIN", str(non_exec))
        monkeypatch.setenv("PATH", "")

        assert find_lean_validator(str(base_dir)) is None

    def test_falls_back_to_path_when_local_and_env_absent(self, tmp_path, monkeypatch):
        base_dir = tmp_path / "empty_proj"
        base_dir.mkdir()
        path_dir = tmp_path / "path_bin"
        path_bin = self._make_executable(path_dir / "validator")

        monkeypatch.delenv("UALBF_VALIDATOR_BIN", raising=False)
        monkeypatch.setenv("PATH", str(path_dir))

        assert find_lean_validator(str(base_dir)) == str(path_bin)

    def test_returns_none_and_fails_closed_when_all_sources_missing(
        self, tmp_path, monkeypatch
    ):
        base_dir = tmp_path / "empty_proj"
        base_dir.mkdir()
        monkeypatch.delenv("UALBF_VALIDATOR_BIN", raising=False)
        monkeypatch.setenv("PATH", str(tmp_path / "empty_path"))

        assert find_lean_validator(str(base_dir)) is None

        cert_file = tmp_path / "tree.json"
        cert_file.write_text(json.dumps(_valid_small_tree()), encoding="utf-8")
        monkeypatch.setattr(verify_cert, "find_lean_validator", lambda _base=None: None)
        with pytest.raises(
            cli_util.CLIInputError,
            match="Compiled Lean 4 validator binary not found",
        ):
            verify_proof_tree_file(str(cert_file))

    def test_setup_lean_validator_script_help(self):
        script = (
            Path(__file__).resolve().parent.parent
            / "scripts"
            / "setup_lean_validator.sh"
        )
        assert script.is_file()
        assert os.access(script, os.X_OK)
        proc = subprocess.run(
            [str(script), "--help"],
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0
        assert "setup_lean_validator.sh" in proc.stdout
        assert "--method" in proc.stdout
