"""Unit tests for auditor.py transactional commits, --check mode, failure categories, stage headers, and CLI errors."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from unittest import mock

import pytest

import auditor


def _minimal_bounds_manifest() -> dict:
    return {
        "omega_bounds": {
            "prasad_sunitha": {
                "proof_bound": 10,
                "engine_justified_gap": 0,
                "is_axiomatic": False,
            },
            "hagis1982": {
                "proof_bound": 10,
                "engine_justified_gap": 0,
                "is_axiomatic": False,
            },
        },
        "search_bounds": {
            "target_min_log10": {"value": 35, "is_axiomatic": False},
            "target_max_log10": {"value": 37, "is_axiomatic": False},
            "sieve_limit": {"value": 1000, "is_axiomatic": False},
            "max_exponent": {"value": 4, "is_axiomatic": False},
            "prefix_stop_threshold": {"value": 100, "is_axiomatic": False},
            "pollard_rho": {
                "iteration_limit": 100,
                "batch_size": 10,
                "is_axiomatic": False,
            },
            "raycast": {
                "chunk_size": 10,
                "is_axiomatic": False,
            },
        },
        "euler_ceiling": {"num": 2, "den": 1, "is_axiomatic": False},
        "overflow_threshold": {"num": 2, "den": 1, "is_axiomatic": False},
    }


def _setup_fake_workspace(
    tmp_path: Path,
    *,
    with_cargo_toml: bool = True,
    host_manifest_content: str | None = None,
) -> Path:
    (tmp_path / "bounds_manifest.json").write_text(
        json.dumps(_minimal_bounds_manifest()), encoding="utf-8"
    )
    (tmp_path / "lean4-proofs").mkdir(parents=True, exist_ok=True)
    (tmp_path / "rust-engine" / "src").mkdir(parents=True, exist_ok=True)
    (tmp_path / "rust-engine" / "src" / "verus_proofs.rs").write_text(
        "verus! {}", encoding="utf-8"
    )
    if with_cargo_toml:
        (tmp_path / "Cargo.toml").write_text("[workspace]\n", encoding="utf-8")
    manifest_path = tmp_path / "proof_manifest.json"
    if host_manifest_content is not None:
        manifest_path.write_text(host_manifest_content, encoding="utf-8")
    return manifest_path


def _standard_axioms_stdout() -> str:
    return "\n".join(
        f"'{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for thm in auditor.CORE_THEOREMS
    )


class TestTransactionalManifestCommit:
    def test_verification_cli_runtime_error_leaves_host_manifest_unchanged_and_formats_cli_error(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        original_bytes = (
            json.dumps(
                {
                    "theorems": [],
                    "verified_logic_hash": "a" * 64,
                    "verified_extension_hash": "b" * 64,
                },
                indent=2,
            )
            + "\n"
        )
        host_manifest = _setup_fake_workspace(
            tmp_path, with_cargo_toml=True, host_manifest_content=original_bytes
        )

        def fake_subprocess_run(cmd, *args, **kwargs):
            cmd_str = (
                " ".join(str(c) for c in cmd) if isinstance(cmd, list) else str(cmd)
            )
            if "hash-tcb" in cmd_str:
                return mock.Mock(
                    returncode=1, stdout="", stderr="verification_cli boom"
                )
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main([])

        assert exc_info.value.code == 1
        assert host_manifest.read_text(encoding="utf-8") == original_bytes
        captured = capsys.readouterr()
        assert "ERROR: Failed to compute verified_logic_hash" in captured.err
        assert "Hint:" in captured.err
        assert "Traceback" not in captured.err

    def test_cargo_build_failure_leaves_host_manifest_unchanged_and_formats_cli_error(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        original_bytes = '{"theorems": [], "verified_logic_hash": "deadbeef"}\n'
        host_manifest = _setup_fake_workspace(
            tmp_path, with_cargo_toml=True, host_manifest_content=original_bytes
        )

        def failing_ensure():
            raise subprocess.CalledProcessError(
                returncode=101,
                cmd=["cargo", "build", "--release", "-p", "verification-lib"],
                stderr="error[E0433]: failed to resolve",
            )

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", failing_ensure)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main([])

        assert exc_info.value.code == 1
        assert host_manifest.read_text(encoding="utf-8") == original_bytes
        captured = capsys.readouterr()
        assert "ERROR: Toolchain command failed with exit code 101" in captured.err
        assert "cargo build" in captured.err
        assert "Hint:" in captured.err
        assert "Traceback" not in captured.err

    def test_atomic_copy_leaves_no_temp_files(self, tmp_path: Path) -> None:
        src = tmp_path / "src_manifest.json"
        dst = tmp_path / "proof_manifest.json"
        src.write_text('{"ok": true}\n', encoding="utf-8")

        auditor._atomic_copy_file(str(src), str(dst))

        assert dst.read_text(encoding="utf-8") == '{"ok": true}\n'
        leftover_tmps = list(tmp_path.glob(".proof_manifest.*.tmp"))
        assert leftover_tmps == []


class TestCheckMode:
    def test_parse_args_supports_check_flag(self) -> None:
        assert auditor.parse_args([]).check is False
        assert auditor.parse_args(["--check"]).check is True

    def test_check_mode_exits_1_on_drift_and_never_modifies_host_manifest(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        stale_content = (
            json.dumps({"theorems": [], "verified_logic_hash": "stale"}, indent=2)
            + "\n"
        )
        host_manifest = _setup_fake_workspace(
            tmp_path, with_cargo_toml=False, host_manifest_content=stale_content
        )

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--check"])

        assert exc_info.value.code == 1
        assert host_manifest.read_text(encoding="utf-8") == stale_content
        captured = capsys.readouterr()
        assert "Manifest drift detected" in captured.err
        assert "out of sync" in captured.err
        assert "Proof manifest generated at proof_manifest.json" not in captured.out

    def test_check_mode_exits_0_when_manifest_matches(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        host_manifest = _setup_fake_workspace(tmp_path, with_cargo_toml=False)

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        # First generate a fresh manifest in default write mode
        auditor.main([])
        assert host_manifest.exists()
        expected_bytes = host_manifest.read_bytes()
        expected_mtime_ns = host_manifest.stat().st_mtime_ns
        capsys.readouterr()

        # Now verify with --check: should exit 0 and not modify host manifest
        auditor.main(["--check"])
        captured = capsys.readouterr()
        assert "Proof manifest check passed" in captured.out
        assert host_manifest.read_bytes() == expected_bytes
        assert host_manifest.stat().st_mtime_ns == expected_mtime_ns

    def test_check_mode_exits_1_when_host_manifest_missing(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        host_manifest = _setup_fake_workspace(tmp_path, with_cargo_toml=False)
        assert not host_manifest.exists()

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--check"])

        assert exc_info.value.code == 1
        assert not host_manifest.exists()
        captured = capsys.readouterr()
        assert "host manifest not found" in captured.err


class TestFailureCategoriesAndOrdering:
    def test_lean_build_failure_reports_exact_category_without_sorry_message(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[:3] == ["lake", "build", "UALBF"]:
                return mock.Mock(returncode=1, stdout="", stderr="lean build error")
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.delenv("GITHUB_ACTIONS", raising=False)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.shutil, "which", lambda name: "/usr/bin/lake")
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.generate_manifest()

        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "Lean build failed" in captured.err
        assert "sorry" not in captured.err
        assert "Proof manifest generated at proof_manifest.json" not in captured.out

    def test_lean_timeout_reports_exact_category_without_sorry_message(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        from auditor_lib.manifest_lean import LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS

        _setup_fake_workspace(tmp_path, with_cargo_toml=False)
        observed_timeouts: list[int | None] = []

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] == "lean":
                if any(str(arg).endswith("find_axioms.lean") for arg in cmd):
                    observed_timeouts.append(kwargs.get("timeout"))
                return mock.Mock(returncode=1, stdout="", stderr="direct lean failed")
            if isinstance(cmd, list) and cmd[:3] == ["lake", "env", "lean"]:
                observed_timeouts.append(kwargs.get("timeout"))
                raise subprocess.TimeoutExpired(
                    cmd=cmd, timeout=LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.generate_manifest()

        assert exc_info.value.code == 1
        assert observed_timeouts == [
            LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS,
            LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS,
        ]
        captured = capsys.readouterr()
        assert (
            f"timed out after {LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS} seconds"
            in captured.err
        )
        assert "sorry" not in captured.err
        assert "Lean theorem resolution failed" not in captured.err

    def test_cross_language_binding_mismatch_reports_exact_category(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)
        (tmp_path / "semantic_verification_report.md").write_text(
            "## 1. Broken Binding\n"
            "- **Lean Theorem:** `nonexistent_lean_sym_999`\n"
            "- **Rust Implementation:** `nonexistent_rust_fn_999`\n",
            encoding="utf-8",
        )

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.generate_manifest()

        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "Cross-language binding verification failed" in captured.err
        assert "sorry" not in captured.err

    def test_doc_and_import_checks_run_before_completion_summary(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: False)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: False)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.generate_manifest()

        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "Documentation consistency checks failed" in captured.err
        assert "Python import policy checks failed" in captured.err
        assert "sorry" not in captured.err
        assert "Proof manifest generated at proof_manifest.json" not in captured.out


class TestStageProgressHeadersAndCliBoundary:
    def test_stage_headers_emitted_sequentially_to_stderr(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=True)

        def fake_subprocess_run(cmd, *args, **kwargs):
            cmd_str = (
                " ".join(str(c) for c in cmd) if isinstance(cmd, list) else str(cmd)
            )
            if isinstance(cmd, list) and cmd[:2] == ["cargo", "build"]:
                return mock.Mock(returncode=0, stdout="", stderr="")
            if "hash-tcb" in cmd_str:
                return mock.Mock(returncode=0, stdout="c" * 64 + "\n", stderr="")
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.delenv("GITHUB_ACTIONS", raising=False)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.shutil, "which", lambda name: "/usr/bin/lake")
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        auditor.generate_manifest()

        captured = capsys.readouterr()
        err = captured.err
        assert "[auditor] Stage:" not in captured.out

        cargo_idx = err.find("Building verification-lib and verification_cli via cargo")
        cache_idx = err.find("Fetching Mathlib cache via lake exe cache get")
        pw_idx = err.find("Building ProofWidgets via lake build proofwidgets")
        ualbf_idx = err.find("Building Lean 4 proofs via lake build UALBF")
        lean_idx = err.find("Extracting Lean 4 theorem axioms via lean")
        logic_idx = err.find("Computing verified_logic_hash via verification_cli")
        ext_idx = err.find("Computing verified_extension_hash via verification_cli")

        indices = [
            cargo_idx,
            cache_idx,
            pw_idx,
            ualbf_idx,
            lean_idx,
            logic_idx,
            ext_idx,
        ]
        assert all(i != -1 for i in indices), f"Missing stage headers in stderr:\n{err}"
        assert indices == sorted(indices), f"Stage headers out of order:\n{err}"

    @pytest.mark.parametrize(
        "exc_to_raise,expected_fragment",
        [
            (
                FileNotFoundError(2, "No such file", "cargo"),
                "Required file or executable not found: cargo",
            ),
            (ValueError("Invalid UALBF_THREADS='abc'"), "Invalid UALBF_THREADS='abc'"),
        ],
    )
    def test_cli_boundary_formats_file_not_found_and_value_error(
        self,
        monkeypatch: pytest.MonkeyPatch,
        capsys,
        exc_to_raise: Exception,
        expected_fragment: str,
    ) -> None:
        def raise_exc(*args, **kwargs):
            raise exc_to_raise

        monkeypatch.setattr(auditor, "generate_manifest", raise_exc)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main([])

        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert expected_fragment in captured.err
        assert "Hint:" in captured.err
        assert "Traceback" not in captured.err


class TestAuditorJsonModeAndTypedExitCodes:
    def test_json_mode_check_success_emits_clean_stdout_and_keeps_stages_on_stderr(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        # Generate baseline manifest first
        auditor.main([])
        capsys.readouterr()

        # Run --check --json
        auditor.main(["--check", "--json"])
        captured = capsys.readouterr()
        assert "Proof manifest check passed" not in captured.out
        assert "[auditor] Stage:" not in captured.out
        assert "[auditor] Stage:" in captured.err

        payload = json.loads(captured.out)
        assert payload["status"] == "ok"
        assert payload["tool"] == "auditor"
        assert payload["check_mode"] is True
        assert payload["exit_code"] == 0
        assert payload["theorem_count"] == (
            len(auditor.CORE_THEOREMS) + len(auditor.CONJECTURAL_THEOREMS)
        )
        assert isinstance(payload["verified_logic_hash"], str)
        assert isinstance(payload["verified_extension_hash"], str)
        assert payload["failure_categories"] == {}

    def test_json_mode_manifest_drift_exits_3(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        stale_content = (
            json.dumps({"theorems": [], "verified_logic_hash": "stale"}, indent=2)
            + "\n"
        )
        _setup_fake_workspace(
            tmp_path, with_cargo_toml=False, host_manifest_content=stale_content
        )

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--check", "--json"])

        assert exc_info.value.code == 3
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "auditor"
        assert payload["check_mode"] is True
        assert payload["exit_code"] == 3
        assert "manifest_drift" in payload["failure_categories"]

    def test_json_mode_cross_language_binding_failure_exits_3(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)
        (tmp_path / "semantic_verification_report.md").write_text(
            "## 1. Broken Binding\n"
            "- **Lean Theorem:** `nonexistent_lean_sym_999`\n"
            "- **Rust Implementation:** `nonexistent_rust_fn_999`\n",
            encoding="utf-8",
        )

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--json"])

        assert exc_info.value.code == 3
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["exit_code"] == 3
        assert "cross_language_bindings" in payload["failure_categories"]

    def test_json_mode_unapproved_axiom_exits_3(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)
        sorry_stdout = "\n".join(
            f"'{thm}' depends on axioms: [propext, sorryAx]"
            for thm in auditor.CORE_THEOREMS
        )

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(returncode=0, stdout=sorry_stdout, stderr="")
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--json"])

        assert exc_info.value.code == 3
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["exit_code"] == 3
        assert "unapproved_axiom_or_sorry" in payload["failure_categories"]

    def test_json_mode_policy_failure_exits_2(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: False)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--json"])

        assert exc_info.value.code == 2
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["exit_code"] == 2
        assert "documentation" in payload["failure_categories"]

    @pytest.mark.parametrize(
        "exc_to_raise,expected_exit,expected_category",
        [
            (
                subprocess.CalledProcessError(
                    returncode=101,
                    cmd=["cargo", "build"],
                    stderr="build failed",
                ),
                1,
                "toolchain_error",
            ),
            (
                ValueError("Invalid UALBF_THREADS='abc'"),
                2,
                "config_error",
            ),
        ],
    )
    def test_json_mode_early_failure_sets_null_fields_and_typed_exit(
        self,
        monkeypatch: pytest.MonkeyPatch,
        capsys,
        exc_to_raise: Exception,
        expected_exit: int,
        expected_category: str,
    ) -> None:
        def raise_exc(*args, **kwargs):
            raise exc_to_raise

        monkeypatch.setattr(auditor, "generate_manifest", raise_exc)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--check", "--json"])

        assert exc_info.value.code == expected_exit
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "auditor"
        assert payload["check_mode"] is True
        assert payload["exit_code"] == expected_exit
        assert payload["theorem_count"] is None
        assert payload["verified_logic_hash"] is None
        assert payload["verified_extension_hash"] is None
        assert expected_category in payload["failure_categories"]

    def test_new_rust_source_file_triggers_tcb_manifest_drift_in_check_mode(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        host_manifest = _setup_fake_workspace(tmp_path, with_cargo_toml=True)
        (tmp_path / "rust-engine" / "Cargo.toml").write_text(
            '[package]\nname = "ualbf_engine"\n', encoding="utf-8"
        )
        (tmp_path / "rust-engine" / "build.rs").write_text(
            "fn main() {}\n", encoding="utf-8"
        )
        (tmp_path / "rust-engine" / "build").mkdir(parents=True, exist_ok=True)
        (tmp_path / "rust-engine" / "build" / "bounds.rs").write_text(
            "// build bounds\n", encoding="utf-8"
        )
        (tmp_path / "rust-engine" / "ualbf-macros" / "src").mkdir(
            parents=True, exist_ok=True
        )
        (tmp_path / "rust-engine" / "ualbf-macros" / "src" / "lib.rs").write_text(
            "// macro\n", encoding="utf-8"
        )
        (tmp_path / "verification-lib" / "src").mkdir(parents=True, exist_ok=True)
        (tmp_path / "verification-lib" / "src" / "manifest.rs").write_text(
            "// manifest gate\n", encoding="utf-8"
        )

        real_cli = (
            Path(__file__).resolve().parent.parent
            / "target"
            / "release"
            / "verification_cli"
        )
        if not real_cli.exists():
            pytest.skip("verification_cli binary not built")

        real_run = subprocess.run

        def fake_subprocess_run(cmd, *args, **kwargs):
            cmd_str = (
                " ".join(str(c) for c in cmd) if isinstance(cmd, list) else str(cmd)
            )
            if "hash-tcb" in cmd_str:
                idx = cmd.index("hash-tcb")
                return real_run(
                    [str(real_cli)] + list(cmd[idx:]),
                    capture_output=True,
                    text=True,
                )
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        # Generate initial synced manifest
        auditor.generate_manifest(check=False, json_mode=False)
        capsys.readouterr()
        initial_manifest = json.loads(host_manifest.read_text(encoding="utf-8"))
        assert "tcb_files" in initial_manifest
        assert any(
            e["file"] == "rust-engine/ualbf-macros/src/lib.rs"
            for e in initial_manifest["tcb_files"]
        )

        # Add a new .rs file under rust-engine/src/ without regenerating proof_manifest.json
        (tmp_path / "rust-engine" / "src" / "new_pruning_module.rs").write_text(
            "pub fn new_prune() -> bool { false }\n", encoding="utf-8"
        )

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--check", "--json"])
        assert exc_info.value.code != 0
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert "manifest_drift" in payload["failure_categories"]

    def test_json_mode_mock_lean_emits_config_error_and_exits_2(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)
        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("MOCK_LEAN", "1")

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--json"])

        assert exc_info.value.code == 2
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "auditor"
        assert payload["mode"] == "generate"
        assert payload["exit_code"] == 2
        assert payload["error_code"] == "config_error"
        assert "MOCK_LEAN is forbidden" in payload["message"]
        assert isinstance(payload["summary"], dict)
        assert isinstance(payload["diagnostics"], list) and payload["diagnostics"]

    def test_json_mode_missing_repo_root_emits_config_error_and_exits_2(
        self, tmp_path: Path, capsys
    ) -> None:
        missing_root = str(tmp_path / "does_not_exist")

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--json", "--repo-root", missing_root])

        assert exc_info.value.code == 2
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "auditor"
        assert payload["mode"] == "generate"
        assert payload["exit_code"] == 2
        assert payload["error_code"] == "config_error"
        assert missing_root in payload["message"]
        assert isinstance(payload["summary"], dict)
        assert isinstance(payload["diagnostics"], list) and payload["diagnostics"]

    def test_text_mode_missing_repo_root_exits_1(self, tmp_path: Path, capsys) -> None:
        missing_root = str(tmp_path / "does_not_exist")

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--repo-root", missing_root])

        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert missing_root in captured.err
        assert "Traceback" not in captured.err

    def test_json_mode_trial_division_limit_mismatch_exits_3(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)
        bounds = _minimal_bounds_manifest()
        bounds["search_bounds"]["trial_division_limit"] = {
            "value": 5000000,
            "is_axiomatic": False,
        }
        (tmp_path / "bounds_manifest.json").write_text(
            json.dumps(bounds), encoding="utf-8"
        )
        constants_dir = tmp_path / "lean4-proofs" / "UALBF"
        constants_dir.mkdir(parents=True, exist_ok=True)
        (constants_dir / "ManifestConstants.lean").write_text(
            "def TRIAL_DIVISION_LIMIT : Nat := 10000000\n", encoding="utf-8"
        )

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--json"])

        assert exc_info.value.code == 3
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["tool"] == "auditor"
        assert payload["mode"] == "generate"
        assert payload["exit_code"] == 3
        assert payload["error_code"] == "manifest_error"
        assert "trial_division_limit mismatch" in payload["message"]
        assert isinstance(payload["summary"], dict)
        assert isinstance(payload["diagnostics"], list) and payload["diagnostics"]

    def test_json_mode_common_envelope_fields_present_on_success_and_drift(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys
    ) -> None:
        _setup_fake_workspace(tmp_path, with_cargo_toml=False)

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0, stdout=_standard_axioms_stdout(), stderr=""
                )
            return mock.Mock(returncode=0, stdout="", stderr="")

        monkeypatch.chdir(tmp_path)
        monkeypatch.setenv("GITHUB_ACTIONS", "true")
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "ensure_verification_lib", lambda: None)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        auditor.main(["--json"])
        ok_payload = json.loads(capsys.readouterr().out)
        for key in ("status", "tool", "mode", "exit_code", "summary", "diagnostics"):
            assert key in ok_payload
        assert ok_payload["status"] == "ok"
        assert ok_payload["mode"] == "generate"
        assert ok_payload["diagnostics"] == []

        # Introduce drift and run --check --json
        (tmp_path / "proof_manifest.json").write_text('{"theorems": []}\n')
        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--check", "--json"])
        assert exc_info.value.code == 3
        err_payload = json.loads(capsys.readouterr().out)
        for key in (
            "status",
            "tool",
            "mode",
            "exit_code",
            "summary",
            "diagnostics",
            "error_code",
            "message",
        ):
            assert key in err_payload
        assert err_payload["status"] == "error"
        assert err_payload["mode"] == "check"
        assert err_payload["error_code"] == "manifest_drift"
        assert "out of sync" in err_payload["message"]
