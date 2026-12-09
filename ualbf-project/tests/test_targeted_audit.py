"""Unit tests for read-only targeted --theorem and --file audit mode."""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from unittest import mock

import pytest

import auditor
import cli_util
from auditor_lib.manifest_lean import _derive_lean_module_imports

PROJECT_DIR = Path(__file__).resolve().parent.parent


def _setup_targeted_workspace(
    tmp_path: Path,
    *,
    manifest_content: str | None = '{"theorems": [], "verified_logic_hash": "keep"}\n',
) -> tuple[Path, dict[str, Path]]:
    """Create a minimal workspace with sample Lean files and host metadata files."""
    proofs_dir = tmp_path / "lean4-proofs"
    abundancy_file = proofs_dir / "UALBF" / "QPN" / "AbundancyBound.lean"
    abundancy_file.parent.mkdir(parents=True, exist_ok=True)
    abundancy_file.write_text(
        "namespace UALBF.QPN.AbundancyBound\n"
        "theorem abundancy_starvation : True := trivial\n"
        "theorem qpn_abundancy_target : True := trivial\n"
        "end UALBF.QPN.AbundancyBound\n",
        encoding="utf-8",
    )

    engine_file = proofs_dir / "UALBF" / "Engine" / "SearchState.lean"
    engine_file.parent.mkdir(parents=True, exist_ok=True)
    engine_file.write_text(
        "namespace UALBF.Engine\n"
        "theorem ruleA_safe : True := trivial\n"
        "theorem ruleB_safe : True := trivial\n"
        "end UALBF.Engine\n",
        encoding="utf-8",
    )

    helper_file = proofs_dir / "UALBF" / "Basic.lean"
    helper_file.parent.mkdir(parents=True, exist_ok=True)
    helper_file.write_text("def helperDef : Nat := 1\n", encoding="utf-8")

    # Include lake-manifest.json and lakefile.lean to verify read-only guarantee
    lake_manifest = proofs_dir / "lake-manifest.json"
    lake_manifest.write_text(
        json.dumps({"packages": [{"name": "mathlib", "type": "git"}]}),
        encoding="utf-8",
    )
    lakefile = proofs_dir / "lakefile.lean"
    lakefile.write_text(
        'require mathlib from git "https://github.com/leanprover-community/mathlib4.git"\n',
        encoding="utf-8",
    )

    manifest_path = tmp_path / "proof_manifest.json"
    if manifest_content is not None:
        manifest_path.write_text(manifest_content, encoding="utf-8")

    return manifest_path, {
        "abundancy": abundancy_file,
        "engine": engine_file,
        "helper": helper_file,
        "lake_manifest": lake_manifest,
        "lakefile": lakefile,
    }


class TestTargetedCliParsing:
    def test_parse_args_repeatable_theorem_and_file_flags(self) -> None:
        default_args = auditor.parse_args([])
        assert default_args.theorem == []
        assert default_args.file == []

        args = auditor.parse_args(
            [
                "--theorem",
                "UALBF.Engine.ruleA_safe",
                "--theorem",
                "ruleB_safe",
                "--file",
                "UALBF/QPN/AbundancyBound.lean",
                "--file",
                "UALBF/Engine/SearchState.lean",
            ]
        )
        assert args.theorem == ["UALBF.Engine.ruleA_safe", "ruleB_safe"]
        assert args.file == [
            "UALBF/QPN/AbundancyBound.lean",
            "UALBF/Engine/SearchState.lean",
        ]

    @pytest.mark.parametrize(
        "extra_args",
        [
            ["--check", "--theorem", "UALBF.Engine.ruleA_safe"],
            ["--check", "--file", "UALBF/QPN/AbundancyBound.lean"],
        ],
    )
    def test_check_combined_with_filter_rejected_with_config_error(
        self, extra_args: list[str], capsys: pytest.CaptureFixture[str]
    ) -> None:
        with pytest.raises(SystemExit) as exc_info:
            auditor.main(extra_args)
        assert exc_info.value.code == cli_util.EXIT_CONFIG_ERROR
        captured = capsys.readouterr()
        assert "--check" in captured.err
        assert "Hint:" in captured.err

    def test_check_combined_with_filter_json_emits_structured_error(
        self, capsys: pytest.CaptureFixture[str]
    ) -> None:
        with pytest.raises(SystemExit) as exc_info:
            auditor.main(["--check", "--theorem", "UALBF.Engine.ruleA_safe", "--json"])
        assert exc_info.value.code == cli_util.EXIT_CONFIG_ERROR
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["mode"] == "targeted"
        assert payload["targeted_mode"] is True
        assert payload["exit_code"] == cli_util.EXIT_CONFIG_ERROR
        assert payload["error_code"] == "config_error"
        assert isinstance(payload["summary"], dict)
        assert payload["summary"]["targeted_mode"] is True
        assert isinstance(payload["diagnostics"], list) and payload["diagnostics"]
        assert "config_error" in payload["failure_categories"]


class TestModuleImportDerivation:
    def test_derive_lean_module_imports_minimal_and_deduplicated(self) -> None:
        imports = _derive_lean_module_imports(
            [
                "UALBF/QPN/AbundancyBound.lean",
                "./UALBF/Engine/SearchState.lean",
                "lean4-proofs/UALBF/QPN/AbundancyBound.lean",
            ]
        )
        assert imports == [
            "UALBF.QPN.AbundancyBound",
            "UALBF.Engine.SearchState",
        ]

    def test_derive_lean_module_imports_fallback_on_empty(self) -> None:
        assert _derive_lean_module_imports([]) == ["UALBF"]


class TestTargetedAuditExecution:
    def test_theorem_filter_skips_staging_tcb_and_writes_minimal_temp_probe(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        original_manifest = '{"theorems": [], "verified_logic_hash": "unchanged"}\n'
        manifest_path, tracked = _setup_targeted_workspace(
            tmp_path, manifest_content=original_manifest
        )
        mtimes_before = {k: p.stat().st_mtime_ns for k, p in tracked.items()}
        manifest_mtime_before = manifest_path.stat().st_mtime_ns

        captured_probes: list[tuple[str, str]] = []
        called_cmds: list[list[str]] = []

        def fake_subprocess_run(cmd, *args, **kwargs):
            called_cmds.append(list(cmd))
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                probe_path = cmd[-1]
                assert os.path.isabs(probe_path)
                assert not probe_path.startswith(str(tmp_path))
                assert os.path.exists(probe_path)
                probe_content = Path(probe_path).read_text(encoding="utf-8")
                captured_probes.append((probe_path, probe_content))
                return mock.Mock(
                    returncode=0,
                    stdout=(
                        "'UALBF.QPN.AbundancyBound.abundancy_starvation' "
                        "depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                    ),
                    stderr="",
                )
            raise AssertionError(
                f"Unexpected subprocess command in targeted mode: {cmd}"
            )

        def fail_if_called(*args, **kwargs):
            raise AssertionError("Should not be called in targeted mode")

        monkeypatch.setattr(auditor, "_setup_staging_workspace", fail_if_called)
        monkeypatch.setattr(auditor, "ensure_verification_lib", fail_if_called)
        monkeypatch.setattr(auditor, "check_documentation", fail_if_called)
        monkeypatch.setattr(auditor, "check_imports", fail_if_called)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(
            auditor,
            "CORE_THEOREMS",
            [
                "UALBF.QPN.AbundancyBound.abundancy_starvation",
                "UALBF.QPN.AbundancyBound.qpn_abundancy_target",
                "UALBF.Engine.ruleA_safe",
                "UALBF.Engine.ruleB_safe",
            ],
        )
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        auditor.main(
            [
                "--repo-root",
                str(tmp_path),
                "--theorem",
                "abundancy_starvation",
            ]
        )

        captured = capsys.readouterr()
        assert (
            "PASS UALBF.QPN.AbundancyBound.abundancy_starvation (proven)"
            in captured.out
        )
        assert "proof_manifest.json unchanged" in captured.out
        assert "ruleA_safe" not in captured.out

        assert len(captured_probes) == 1
        probe_path, probe_content = captured_probes[0]
        assert "import UALBF.QPN.AbundancyBound\n" in probe_content
        assert "import UALBF\n" not in probe_content
        assert (
            "#print axioms UALBF.QPN.AbundancyBound.abundancy_starvation\n"
            in probe_content
        )
        assert "ruleA_safe" not in probe_content
        # Temp probe file must be cleaned up
        assert not os.path.exists(probe_path)

        # No verification_cli or cargo calls
        assert all(
            "hash-tcb" not in " ".join(c) and c[0] != "cargo" for c in called_cmds
        )

        # Host proof_manifest.json and all tracked Lean/Lake files remain untouched
        assert manifest_path.read_text(encoding="utf-8") == original_manifest
        assert manifest_path.stat().st_mtime_ns == manifest_mtime_before
        for k, p in tracked.items():
            assert p.stat().st_mtime_ns == mtimes_before[k], f"{k} mtime was mutated!"
        assert not (tmp_path / "lean4-proofs" / "find_axioms.lean").exists()

    def test_file_filter_resolves_all_theorems_in_file_and_detects_sorry(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        manifest_path, _ = _setup_targeted_workspace(tmp_path, manifest_content=None)
        captured_probe_contents: list[str] = []

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                captured_probe_contents.append(
                    Path(cmd[-1]).read_text(encoding="utf-8")
                )
                return mock.Mock(
                    returncode=0,
                    stdout=(
                        "'UALBF.QPN.AbundancyBound.abundancy_starvation' depends on axioms: [propext, sorryAx]\n"
                        "'UALBF.QPN.AbundancyBound.qpn_abundancy_target' depends on axioms: [propext]\n"
                    ),
                    stderr="",
                )
            raise AssertionError(f"Unexpected command: {cmd}")

        monkeypatch.setattr(
            auditor,
            "_setup_staging_workspace",
            lambda *a, **kw: (_ for _ in ()).throw(AssertionError("staging called")),
        )
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(
            auditor,
            "CORE_THEOREMS",
            [
                "UALBF.QPN.AbundancyBound.abundancy_starvation",
                "UALBF.QPN.AbundancyBound.qpn_abundancy_target",
                "UALBF.Engine.ruleA_safe",
            ],
        )
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(
                [
                    "--repo-root",
                    str(tmp_path),
                    "--file",
                    "UALBF/QPN/AbundancyBound.lean",
                    "--json",
                ]
            )

        assert exc_info.value.code == cli_util.EXIT_MANIFEST_ERROR
        assert not manifest_path.exists()

        assert len(captured_probe_contents) == 1
        assert "import UALBF.QPN.AbundancyBound\n" in captured_probe_contents[0]
        assert "import UALBF\n" not in captured_probe_contents[0]
        assert (
            "#print axioms UALBF.QPN.AbundancyBound.abundancy_starvation\n"
            in captured_probe_contents[0]
        )
        assert (
            "#print axioms UALBF.QPN.AbundancyBound.qpn_abundancy_target\n"
            in captured_probe_contents[0]
        )
        assert "ruleA_safe" not in captured_probe_contents[0]

        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["status"] == "error"
        assert payload["targeted_mode"] is True
        assert payload["exit_code"] == cli_util.EXIT_MANIFEST_ERROR
        assert payload["theorem_count"] == 2
        assert payload["selected_theorems"] == [
            "UALBF.QPN.AbundancyBound.abundancy_starvation",
            "UALBF.QPN.AbundancyBound.qpn_abundancy_target",
        ]
        assert payload["selected_files"] == ["UALBF/QPN/AbundancyBound.lean"]
        assert "unapproved_axiom_or_sorry" in payload["failure_categories"]

    def test_targeted_json_mode_success_envelope(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        _setup_targeted_workspace(tmp_path)

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0,
                    stdout="'UALBF.Engine.ruleA_safe' depends on axioms: [propext, Classical.choice]\n",
                    stderr="",
                )
            raise AssertionError(f"Unexpected command: {cmd}")

        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(
            auditor,
            "CORE_THEOREMS",
            ["UALBF.Engine.ruleA_safe", "UALBF.Engine.ruleB_safe"],
        )
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        auditor.main(
            [
                "--repo-root",
                str(tmp_path),
                "--theorem",
                "UALBF.Engine.ruleA_safe",
                "--json",
            ]
        )

        captured = capsys.readouterr()
        assert "[auditor] Stage:" in captured.err
        assert "[auditor] Stage:" not in captured.out
        payload = json.loads(captured.out)
        assert payload["status"] == "ok"
        assert payload["tool"] == "auditor"
        assert payload["mode"] == "targeted"
        assert payload["check_mode"] is False
        assert payload["targeted_mode"] is True
        assert payload["exit_code"] == cli_util.EXIT_SUCCESS
        assert payload["theorem_count"] == 1
        assert payload["selected_theorems"] == ["UALBF.Engine.ruleA_safe"]
        assert payload["selected_files"] == ["UALBF/Engine/SearchState.lean"]
        assert payload["verified_logic_hash"] is None
        assert payload["verified_extension_hash"] is None
        assert payload["failure_categories"] == {}
        assert payload["diagnostics"] == []
        assert payload["summary"]["targeted_mode"] is True

    def test_targeted_file_accepts_lean4_proofs_prefix_and_absolute_path(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        _, tracked = _setup_targeted_workspace(tmp_path)

        def fake_subprocess_run(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[0] in ("lean", "lake"):
                return mock.Mock(
                    returncode=0,
                    stdout="'UALBF.Engine.ruleA_safe' depends on axioms: [propext]\n",
                    stderr="",
                )
            raise AssertionError(f"Unexpected command: {cmd}")

        monkeypatch.setattr(auditor, "check_lean_environment", lambda: True)
        monkeypatch.setattr(auditor, "CORE_THEOREMS", ["UALBF.Engine.ruleA_safe"])
        monkeypatch.setattr(auditor.subprocess, "run", fake_subprocess_run)

        for file_arg in [
            "lean4-proofs/UALBF/Engine/SearchState.lean",
            str(tracked["engine"]),
        ]:
            auditor.main(["--repo-root", str(tmp_path), "--file", file_arg, "--json"])
            payload = json.loads(capsys.readouterr().out)
            assert payload["status"] == "ok"
            assert payload["selected_files"] == ["UALBF/Engine/SearchState.lean"]

    def test_targeted_rejects_unknown_ambiguous_missing_and_empty_file_before_lean(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        _setup_targeted_workspace(tmp_path)

        def fail_lean(*args, **kwargs):
            raise AssertionError("Lean should not be invoked for invalid filters")

        monkeypatch.setattr(auditor, "check_lean_environment", fail_lean)
        monkeypatch.setattr(auditor.subprocess, "run", fail_lean)
        monkeypatch.setattr(
            auditor,
            "CORE_THEOREMS",
            [
                "UALBF.A.dup_thm",
                "UALBF.B.dup_thm",
                "UALBF.Engine.ruleA_safe",
            ],
        )

        # Unknown theorem
        with pytest.raises(SystemExit) as exc_unknown:
            auditor.main(["--repo-root", str(tmp_path), "--theorem", "no_such_thm"])
        assert exc_unknown.value.code == cli_util.EXIT_CONFIG_ERROR
        err = capsys.readouterr().err
        assert "Unknown theorem" in err
        assert "Hint:" in err

        # Ambiguous short name
        with pytest.raises(SystemExit) as exc_ambig:
            auditor.main(["--repo-root", str(tmp_path), "--theorem", "dup_thm"])
        assert exc_ambig.value.code == cli_util.EXIT_CONFIG_ERROR
        err = capsys.readouterr().err
        assert "Ambiguous short theorem name" in err
        assert "UALBF.A.dup_thm" in err
        assert "Hint:" in err

        # Missing file
        with pytest.raises(SystemExit) as exc_missing:
            auditor.main(
                ["--repo-root", str(tmp_path), "--file", "UALBF/DoesNotExist.lean"]
            )
        assert exc_missing.value.code == cli_util.EXIT_CONFIG_ERROR
        err = capsys.readouterr().err
        assert "not found" in err
        assert "Hint:" in err

        # Existing file with no CORE_THEOREMS
        with pytest.raises(SystemExit) as exc_no_thm:
            auditor.main(["--repo-root", str(tmp_path), "--file", "UALBF/Basic.lean"])
        assert exc_no_thm.value.code == cli_util.EXIT_CONFIG_ERROR
        err = capsys.readouterr().err
        assert "No CORE_THEOREMS declarations found" in err
        assert "Hint:" in err

    def test_targeted_preserves_mock_lean_prohibition(
        self,
        tmp_path: Path,
        monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str],
    ) -> None:
        _setup_targeted_workspace(tmp_path)
        monkeypatch.setenv("MOCK_LEAN", "1")
        monkeypatch.setattr(auditor, "CORE_THEOREMS", ["UALBF.Engine.ruleA_safe"])

        with pytest.raises(SystemExit) as exc_info:
            auditor.main(
                [
                    "--repo-root",
                    str(tmp_path),
                    "--theorem",
                    "UALBF.Engine.ruleA_safe",
                ]
            )
        assert exc_info.value.code == cli_util.EXIT_CONFIG_ERROR
        assert "MOCK_LEAN is forbidden" in capsys.readouterr().err

        with pytest.raises(SystemExit) as json_exc:
            auditor.main(
                [
                    "--repo-root",
                    str(tmp_path),
                    "--theorem",
                    "UALBF.Engine.ruleA_safe",
                    "--json",
                ]
            )
        assert json_exc.value.code == cli_util.EXIT_CONFIG_ERROR
        payload = json.loads(capsys.readouterr().out)
        assert payload["status"] == "error"
        assert payload["mode"] == "targeted"
        assert payload["error_code"] == "config_error"
        assert "MOCK_LEAN is forbidden" in payload["message"]


class TestMakefileTargetedAudit:
    def test_makefile_audit_skips_verification_lib_when_filtering(self) -> None:
        unfiltered = subprocess.run(
            ["make", "-n", "audit"],
            cwd=str(PROJECT_DIR),
            capture_output=True,
            text=True,
            check=False,
        )
        assert unfiltered.returncode == 0, unfiltered.stderr
        assert "verification-lib" in unfiltered.stdout
        assert "python3 auditor.py" in unfiltered.stdout

        by_theorem = subprocess.run(
            ["make", "-n", "audit", "THEOREM=UALBF.Engine.ruleA_safe"],
            cwd=str(PROJECT_DIR),
            capture_output=True,
            text=True,
            check=False,
        )
        assert by_theorem.returncode == 0, by_theorem.stderr
        assert "cargo build" not in by_theorem.stdout
        assert (
            'python3 auditor.py --theorem "UALBF.Engine.ruleA_safe"'
            in by_theorem.stdout
        )

        by_file = subprocess.run(
            ["make", "-n", "audit", "FILE=UALBF/QPN/AbundancyBound.lean"],
            cwd=str(PROJECT_DIR),
            capture_output=True,
            text=True,
            check=False,
        )
        assert by_file.returncode == 0, by_file.stderr
        assert "cargo build" not in by_file.stdout
        assert (
            'python3 auditor.py --file "UALBF/QPN/AbundancyBound.lean"'
            in by_file.stdout
        )
