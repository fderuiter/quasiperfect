import sys
from pathlib import Path
from unittest.mock import MagicMock, patch

import pytest

import check_python_quality

project_root = Path(__file__).resolve().parent.parent


def test_resolve_project_root():
    root = check_python_quality.resolve_project_root()
    assert (root / "scripts" / "check_python_quality.py").exists()


def test_run_optional_linter_missing_module_fails_closed(capsys):
    with (
        patch("importlib.util.find_spec", return_value=None),
        patch("shutil.which", return_value=None),
    ):
        result = check_python_quality.run_optional_linter(
            "non_existent_linter_xyz", ["."], project_root
        )
        assert result is False  # Missing linter must fail closed by default
        captured = capsys.readouterr()
        assert "[ERROR]" in captured.err
        assert "non_existent_linter_xyz" in captured.err
        assert "pip install non_existent_linter_xyz" in captured.err
        assert "--allow-missing-tools" in captured.err


def test_run_optional_linter_missing_module_allowed(capsys):
    with (
        patch("importlib.util.find_spec", return_value=None),
        patch("shutil.which", return_value=None),
    ):
        result = check_python_quality.run_optional_linter(
            "non_existent_linter_xyz",
            ["."],
            project_root,
            allow_missing_tools=True,
        )
        assert result is True
        captured = capsys.readouterr()
        assert "[WARNING]" in captured.out
        assert "non_existent_linter_xyz" in captured.out
        assert "pip install non_existent_linter_xyz" in captured.out


def test_run_optional_linter_path_fallback_succeeds():
    mock_completed_proc = MagicMock(returncode=0)
    with (
        patch("importlib.util.find_spec", return_value=None),
        patch("shutil.which", return_value="/usr/local/bin/ruff"),
        patch("subprocess.run", return_value=mock_completed_proc) as mock_run,
    ):
        result = check_python_quality.run_optional_linter(
            "ruff", ["format", "--check", "."], project_root
        )
        assert result is True
        mock_run.assert_called_once()
        cmd = mock_run.call_args[0][0]
        assert cmd == ["/usr/local/bin/ruff", "format", "--check", "."]


def test_run_optional_linter_path_fallback_propagates_failure(capsys):
    mock_completed_proc = MagicMock(returncode=1)
    with (
        patch("importlib.util.find_spec", return_value=None),
        patch("shutil.which", return_value="/usr/local/bin/ruff"),
        patch("subprocess.run", return_value=mock_completed_proc) as mock_run,
    ):
        result = check_python_quality.run_optional_linter(
            "ruff", ["check", "."], project_root
        )
        assert result is False
        mock_run.assert_called_once()
        assert mock_run.call_args[0][0] == ["/usr/local/bin/ruff", "check", "."]
        captured = capsys.readouterr()
        assert "[ERROR]" in captured.err
        assert "ruff" in captured.err


def test_run_optional_linter_present_and_succeeds():
    mock_spec = MagicMock()
    mock_completed_proc = MagicMock(returncode=0)
    with (
        patch("importlib.util.find_spec", return_value=mock_spec),
        patch("subprocess.run", return_value=mock_completed_proc) as mock_run,
    ):
        result = check_python_quality.run_optional_linter(
            "ruff", ["format", "--check", "."], project_root
        )
        assert result is True
        mock_run.assert_called_once()
        args = mock_run.call_args[0][0]
        assert args[0] == sys.executable
        assert args[1:5] == ["-m", "ruff", "format", "--check"]


def test_run_optional_linter_present_and_fails(capsys):
    mock_spec = MagicMock()
    mock_completed_proc = MagicMock(returncode=1)
    with (
        patch("importlib.util.find_spec", return_value=mock_spec),
        patch("subprocess.run", return_value=mock_completed_proc),
    ):
        result = check_python_quality.run_optional_linter("mypy", ["."], project_root)
        assert result is False  # Failed linter should return False
        captured = capsys.readouterr()
        assert "[ERROR]" in captured.err
        assert "mypy" in captured.err


def test_run_unit_tests_missing_pytest_cov_fails_closed(capsys):
    def fake_find_spec(name):
        if name == "pytest":
            return MagicMock()
        if name == "pytest_cov":
            return None
        return None

    with (
        patch("importlib.util.find_spec", side_effect=fake_find_spec),
        patch("subprocess.run") as mock_run,
    ):
        result = check_python_quality.run_unit_tests(project_root)
        assert result is False
        mock_run.assert_not_called()
        captured = capsys.readouterr()
        assert "[ERROR]" in captured.err
        assert "pytest_cov" in captured.err
        assert "pip install pytest-cov" in captured.err
        assert "--allow-missing-tools" in captured.err


def test_run_unit_tests_missing_pytest_cov_allowed_preserves_ignores(capsys):
    def fake_find_spec(name):
        if name == "pytest":
            return MagicMock()
        if name == "pytest_cov":
            return None
        return None

    mock_completed_proc = MagicMock(returncode=0)
    with (
        patch("importlib.util.find_spec", side_effect=fake_find_spec),
        patch("subprocess.run", return_value=mock_completed_proc) as mock_run,
    ):
        result = check_python_quality.run_unit_tests(
            project_root, allow_missing_tools=True
        )
        assert result is True
        mock_run.assert_called_once()
        cmd = mock_run.call_args[0][0]
        assert cmd[:3] == [sys.executable, "-m", "pytest"]
        assert "-o" in cmd
        assert "addopts=" in cmd
        assert not any("test_verify_cert.py" in arg for arg in cmd)
        assert cmd[-2:] == ["tests", "paper"]
        captured = capsys.readouterr()
        assert "[WARNING]" in captured.out
        assert "pytest_cov" in captured.out


def test_run_unit_tests_with_pytest_cov_keeps_addopts():
    mock_completed_proc = MagicMock(returncode=0)
    expected_cov_config = (project_root.parent / "pyproject.toml").resolve()
    with (
        patch("importlib.util.find_spec", return_value=MagicMock()),
        patch("subprocess.run", return_value=mock_completed_proc) as mock_run,
    ):
        result = check_python_quality.run_unit_tests(project_root)
        assert result is True
        assert mock_run.call_count == 2
        pytest_cmd = mock_run.call_args_list[0][0][0]
        assert pytest_cmd == [
            sys.executable,
            "-m",
            "pytest",
            "--cov",
            "--cov-report=term-missing",
            "--cov-report=xml:coverage.xml",
            f"--cov-config={expected_cov_config}",
            "tests",
            "paper",
        ]
        assert "--cov-fail-under=80" not in pytest_cmd
        assert "addopts=" not in pytest_cmd
        gate_cmd = mock_run.call_args_list[1][0][0]
        assert gate_cmd == [
            sys.executable,
            "scripts/check_coverage_gates.py",
            "--python-xml",
            "coverage.xml",
        ]


def test_run_unit_tests_with_pytest_cov_fails_when_tiered_gate_fails():
    pytest_ok = MagicMock(returncode=0)
    gate_fail = MagicMock(returncode=1)
    with (
        patch("importlib.util.find_spec", return_value=MagicMock()),
        patch("subprocess.run", side_effect=[pytest_ok, gate_fail]),
    ):
        result = check_python_quality.run_unit_tests(project_root)
        assert result is False


def test_pyproject_coverage_config_includes_production_and_omits_non_production(
    monkeypatch,
):
    coverage = pytest.importorskip("coverage")
    monkeypatch.chdir(project_root)

    config_path = (project_root.parent / "pyproject.toml").resolve()
    cov = coverage.Coverage(config_file=str(config_path))
    cov._init()
    cov._init_for_start()
    inorout = cov._inorout

    assert cov.config.source == [".", "paper"]

    production_modules = [
        "auditor.py",
        "cert_util.py",
        "cli_util.py",
        "dashboard/__init__.py",
        "dashboard/config.py",
        "dashboard/lean_status.py",
        "dashboard/lifecycle.py",
        "dashboard/telemetry.py",
        "dashboard/trace_writer.py",
        "env_util.py",
        "hash_util.py",
        "lean_util.py",
        "manifest_util.py",
        "matrix_utils.py",
        "paper/ingest_cert.py",
        "time_utils.py",
        "verify_cert.py",
        "verify_metadata.py",
    ]
    assert len(production_modules) == 18

    active_ratchet_modules = [
        "rust-engine/run_gui.py",
        "scripts/auto_merge_policy.py",
        "scripts/check_action_pins.py",
        "scripts/check_coverage_gates.py",
        "scripts/check_literals.py",
        "scripts/check_python_quality.py",
        "scripts/export_lean_specs.py",
        "scripts/export_site_data.py",
        "scripts/parse_latex_log.py",
        "scripts/validate_docs.py",
        "scripts/validate_paper.py",
        "scripts/validate_tuning_guide.py",
        "scripts/verify_paper_sync.py",
    ]

    for rel_path in production_modules + active_ratchet_modules:
        abs_path = (project_root / rel_path).resolve()
        assert abs_path.exists(), f"Expected module missing: {rel_path}"
        disp = inorout.should_trace(str(abs_path))
        assert disp.trace is True, (
            f"Expected {rel_path} to be included in coverage (reason={disp.reason!r})"
        )

    omitted_paths = [
        "tests/test_check_python_quality.py",
        "prototypes/example_proto.py",
        "experimental/example_exp.py",
        "paper/test_ingest_cert.py",
    ]
    for rel_path in omitted_paths:
        abs_path = (project_root / rel_path).resolve()
        disp = inorout.should_trace(str(abs_path))
        assert disp.trace is False, f"Expected {rel_path} to be omitted from coverage"


def test_run_mandatory_script_success():
    mock_completed_proc = MagicMock(returncode=0)
    with patch("subprocess.run", return_value=mock_completed_proc):
        result = check_python_quality.run_mandatory_script(
            [sys.executable, "verify_metadata.py"], "Verify Metadata", project_root
        )
        assert result is True


def test_run_mandatory_script_failure(capsys):
    mock_completed_proc = MagicMock(returncode=2)
    with patch("subprocess.run", return_value=mock_completed_proc):
        result = check_python_quality.run_mandatory_script(
            [sys.executable, "scripts/check_literals.py"],
            "Check Literals",
            project_root,
        )
        assert result is False
        captured = capsys.readouterr()
        assert "[ERROR]" in captured.err


def test_main_execution(monkeypatch):
    monkeypatch.delenv("CI", raising=False)
    # Mocking individual check runners to verify main coordination logic
    with (
        patch("check_python_quality.run_mandatory_script", return_value=True),
        patch(
            "check_python_quality.run_optional_linter", return_value=True
        ) as mock_linter,
        patch("check_python_quality.run_unit_tests", return_value=True) as mock_tests,
    ):
        exit_code = check_python_quality.main([])
        assert exit_code == 0
        called_linters = [
            (call.args[0], call.args[1]) for call in mock_linter.call_args_list
        ]
        assert called_linters == [
            ("ruff", ["format", "--check", "."]),
            ("ruff", ["check", "."]),
            ("mypy", ["."]),
        ]
        for call in mock_linter.call_args_list:
            assert call.kwargs["allow_missing_tools"] is False
        assert mock_tests.call_args.kwargs["allow_missing_tools"] is False


def test_main_execution_failure(monkeypatch):
    monkeypatch.delenv("CI", raising=False)
    with (
        patch("check_python_quality.run_mandatory_script", return_value=False),
        patch("check_python_quality.run_optional_linter", return_value=True),
        patch("check_python_quality.run_unit_tests", return_value=True),
    ):
        exit_code = check_python_quality.main([])
        assert exit_code == 1


@pytest.mark.parametrize("ci_value", [None, "", "0", "false", "FALSE", "no"])
def test_main_allow_missing_tools_outside_ci(monkeypatch, ci_value):
    if ci_value is None:
        monkeypatch.delenv("CI", raising=False)
    else:
        monkeypatch.setenv("CI", ci_value)

    with (
        patch("check_python_quality.run_mandatory_script", return_value=True),
        patch(
            "check_python_quality.run_optional_linter", return_value=True
        ) as mock_linter,
        patch("check_python_quality.run_unit_tests", return_value=True) as mock_tests,
    ):
        exit_code = check_python_quality.main(["--allow-missing-tools"])
        assert exit_code == 0
        for call in mock_linter.call_args_list:
            assert call.kwargs["allow_missing_tools"] is True
        assert mock_tests.call_args.kwargs["allow_missing_tools"] is True


@pytest.mark.parametrize("ci_value", ["1", "true", "TRUE", "True", "yes", "YES"])
def test_main_allow_missing_tools_rejected_in_ci(monkeypatch, capsys, ci_value):
    monkeypatch.setenv("CI", ci_value)
    with (
        patch("check_python_quality.run_mandatory_script") as mock_mandatory,
        patch("check_python_quality.run_optional_linter") as mock_linter,
        patch("check_python_quality.run_unit_tests") as mock_tests,
    ):
        exit_code = check_python_quality.main(["--allow-missing-tools"])
        assert exit_code == 1
        mock_mandatory.assert_not_called()
        mock_linter.assert_not_called()
        mock_tests.assert_not_called()
        captured = capsys.readouterr()
        assert "[ERROR]" in captured.err
        assert "--allow-missing-tools" in captured.err


def test_main_default_runs_check_literals(monkeypatch):
    monkeypatch.delenv("CI", raising=False)
    with (
        patch(
            "check_python_quality.run_mandatory_script", return_value=True
        ) as mock_mandatory,
        patch("check_python_quality.run_optional_linter", return_value=True),
        patch("check_python_quality.run_unit_tests", return_value=True),
    ):
        exit_code = check_python_quality.main([])
        assert exit_code == 0
        called_cmds = [call.args[0] for call in mock_mandatory.call_args_list]
        assert [sys.executable, "scripts/check_literals.py"] in called_cmds


@pytest.mark.parametrize("ci_value", [None, "true"])
def test_main_skip_literals_skips_check_literals(monkeypatch, capsys, ci_value):
    if ci_value is None:
        monkeypatch.delenv("CI", raising=False)
    else:
        monkeypatch.setenv("CI", ci_value)

    with (
        patch(
            "check_python_quality.run_mandatory_script", return_value=True
        ) as mock_mandatory,
        patch("check_python_quality.run_optional_linter", return_value=True),
        patch("check_python_quality.run_unit_tests", return_value=True),
    ):
        exit_code = check_python_quality.main(["--skip-literals"])
        assert exit_code == 0
        called_cmds = [call.args[0] for call in mock_mandatory.call_args_list]
        assert [sys.executable, "scripts/check_literals.py"] not in called_cmds
        assert [sys.executable, "verify_metadata.py"] in called_cmds
        assert [
            sys.executable,
            "scripts/validate_docs.py",
            "--check-specs",
        ] in called_cmds
        assert [sys.executable, "scripts/validate_tuning_guide.py"] in called_cmds
        captured = capsys.readouterr()
        assert "[SKIPPED]" in captured.out
        assert "Check Literals" in captured.out


@pytest.mark.parametrize("ci_value", [None, "true"])
def test_main_skip_static_linters_skips_linters_and_doc_validators(
    monkeypatch, capsys, ci_value
):
    if ci_value is None:
        monkeypatch.delenv("CI", raising=False)
    else:
        monkeypatch.setenv("CI", ci_value)

    with (
        patch(
            "check_python_quality.run_mandatory_script", return_value=True
        ) as mock_mandatory,
        patch(
            "check_python_quality.run_optional_linter", return_value=True
        ) as mock_linter,
        patch("check_python_quality.run_unit_tests", return_value=True) as mock_tests,
    ):
        exit_code = check_python_quality.main(
            ["--skip-literals", "--skip-static-linters"]
        )
        assert exit_code == 0
        called_cmds = [call.args[0] for call in mock_mandatory.call_args_list]
        assert called_cmds == [[sys.executable, "verify_metadata.py"]]
        mock_linter.assert_not_called()
        mock_tests.assert_called_once()
        captured = capsys.readouterr()
        assert "[SKIPPED]" in captured.out
        assert "Static Linters & Doc Validators" in captured.out
