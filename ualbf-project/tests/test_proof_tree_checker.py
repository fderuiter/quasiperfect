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

import cli_util
import verify_cert
from verify_cert import (
    _build_validator_env,
    find_lean_validator,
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


def _run_validator(
    args: list[str], cwd: str | None = None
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

        called: list[str] = []

        monkeypatch.setattr(verify_cert, "verify_meta_certificate", lambda *a, **k: [])
        monkeypatch.setattr(
            verify_cert, "verify_meta_certificate_traces", lambda *a, **k: None
        )

        def _fake_verify_proof_tree(path, validator_bin=None, timeout=300):
            called.append(path)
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
        assert called == [str(tree_file)]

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
                },
            }

        certs_iter = iter([_fake_cert(35, 36), _fake_cert(36, 37)])
        called: list[str] = []

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(
            verify_cert, "build_verified_manifest_context", lambda *a, **k: {}
        )
        monkeypatch.setattr(
            verify_cert, "verify_certificate", lambda *a, **k: next(certs_iter)
        )
        monkeypatch.setattr(verify_cert, "check_continuity", lambda *a, **k: None)
        monkeypatch.setattr(verify_cert, "verify_telemetry_paths", lambda *a, **k: None)

        def _fake_verify_proof_tree(path, validator_bin=None, timeout=300):
            called.append(path)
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
        assert called == [str(tree_file)]


class TestProofTreeBundleVerification:
    """Unit tests for sharded proof-tree bundle verification, parallelism, and checkpointing."""

    def _write_fake_bundle(self, bundle_dir):
        shards_dir = bundle_dir / "shards"
        shards_dir.mkdir(parents=True)
        root_file = bundle_dir / "root.json"
        root_file.write_text('{"bound": 100, "tree": {}}\n', encoding="utf-8")
        s0 = shards_dir / "shard_0000.json"
        s1 = shards_dir / "shard_0001.json"
        s0.write_text('{"shard_id": "shard_0000"}\n', encoding="utf-8")
        s1.write_text('{"shard_id": "shard_0001"}\n', encoding="utf-8")
        manifest = {
            "bound": "100",
            "root_file": "root.json",
            "root_sha256": "a" * 64,
            "shards": [
                {
                    "shard_id": "shard_0000",
                    "file": "shards/shard_0000.json",
                    "sha256": "b" * 64,
                    "ctx": {},
                },
                {
                    "shard_id": "shard_0001",
                    "file": "shards/shard_0001.json",
                    "sha256": "c" * 64,
                    "ctx": {},
                },
            ],
        }
        manifest_path = bundle_dir / "bundle_manifest.json"
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
        return manifest_path

    def test_bundle_parallel_and_resumable_checkpoint(self, tmp_path, monkeypatch):
        bundle_dir = tmp_path / "bundle"
        self._write_fake_bundle(bundle_dir)
        fake_bin = tmp_path / "validator"
        fake_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        fake_bin.chmod(0o755)
        ckpt_path = tmp_path / "ckpt.json"

        calls: list[list[str]] = []

        class _Proc:
            returncode = 0
            stdout = "ok"
            stderr = ""

        def _fake_run(cmd, env=None, capture_output=True, text=True, timeout=None):
            assert timeout is None
            calls.append(list(cmd))
            return _Proc()

        monkeypatch.setattr(verify_cert.subprocess, "run", _fake_run)

        summary1 = verify_cert.verify_proof_tree_bundle(
            str(bundle_dir),
            validator_bin=str(fake_bin),
            workers=2,
            checkpoint_path=str(ckpt_path),
        )
        assert summary1["total_shards"] == 2
        assert summary1["verified_shards"] == 2
        assert summary1["skipped_shards"] == 0
        assert len(calls) == 3  # 1 skeleton + 2 shards

        calls.clear()
        summary2 = verify_cert.verify_proof_tree_bundle(
            str(bundle_dir),
            validator_bin=str(fake_bin),
            workers=2,
            checkpoint_path=str(ckpt_path),
        )
        assert summary2["verified_shards"] == 0
        assert summary2["skipped_shards"] == 2
        assert calls == []

    def test_bundle_rejects_failed_shard_and_preserves_checkpoint_of_succeeded(
        self, tmp_path, monkeypatch
    ):
        bundle_dir = tmp_path / "bundle"
        self._write_fake_bundle(bundle_dir)
        fake_bin = tmp_path / "validator"
        fake_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        fake_bin.chmod(0o755)
        ckpt_path = tmp_path / "ckpt.json"

        class _Proc:
            def __init__(self, rc, stderr=""):
                self.returncode = rc
                self.stdout = ""
                self.stderr = stderr

        def _fake_run(cmd, env=None, capture_output=True, text=True, timeout=None):
            if "--proof-tree-shard" in cmd and "shard_0001" in cmd:
                return _Proc(1, "ERROR: SHA-256 mismatch")
            return _Proc(0)

        monkeypatch.setattr(verify_cert.subprocess, "run", _fake_run)

        with pytest.raises(cli_util.CLIInputError, match="rejected shard 'shard_0001'"):
            verify_cert.verify_proof_tree_bundle(
                str(bundle_dir),
                validator_bin=str(fake_bin),
                workers=1,
                checkpoint_path=str(ckpt_path),
            )

        ckpt = json.loads(ckpt_path.read_text(encoding="utf-8"))
        assert ckpt["skeleton_verified"] is True
        assert "shard_0000" in ckpt["verified_shards"]
        assert "shard_0001" not in ckpt["verified_shards"]

    def test_cli_proof_tree_bundle_routes_flags(self, tmp_path, monkeypatch):
        bundle_dir = tmp_path / "bundle"
        bundle_dir.mkdir()
        captured: dict = {}

        def _fake_bundle(
            path,
            validator_bin=None,
            workers=None,
            checkpoint_path=None,
            timeout=None,
        ):
            captured.update(
                {
                    "path": path,
                    "validator_bin": validator_bin,
                    "workers": workers,
                    "checkpoint_path": checkpoint_path,
                    "timeout": timeout,
                }
            )
            return {"total_shards": 0, "verified_shards": 0, "skipped_shards": 0}

        monkeypatch.setattr(verify_cert, "verify_proof_tree_bundle", _fake_bundle)
        monkeypatch.setattr(
            sys,
            "argv",
            [
                "verify_cert.py",
                "--proof-tree-bundle",
                str(bundle_dir),
                "--workers",
                "4",
                "--checkpoint",
                str(tmp_path / "c.json"),
            ],
        )

        with pytest.raises(SystemExit) as exc:
            verify_cert.main()
        assert exc.value.code == 0
        assert captured == {
            "path": str(bundle_dir),
            "validator_bin": None,
            "workers": 4,
            "checkpoint_path": str(tmp_path / "c.json"),
            "timeout": None,
        }
