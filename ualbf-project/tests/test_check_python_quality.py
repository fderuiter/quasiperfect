import re
import sys
import tomllib
from pathlib import Path
from unittest.mock import MagicMock, patch

import pytest

# Add ualbf-project/scripts to sys.path so we can import check_python_quality directly
project_root = Path(__file__).resolve().parent.parent
scripts_dir = project_root / "scripts"
if str(scripts_dir) not in sys.path:
    sys.path.insert(0, str(scripts_dir))

import check_python_quality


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
        patch("shutil.which", return_value="/usr/local/bin/black"),
        patch("subprocess.run", return_value=mock_completed_proc) as mock_run,
    ):
        result = check_python_quality.run_optional_linter(
            "black", ["--check", "."], project_root
        )
        assert result is True
        mock_run.assert_called_once()
        cmd = mock_run.call_args[0][0]
        assert cmd == ["/usr/local/bin/black", "--check", "."]


def test_run_optional_linter_path_fallback_propagates_failure(capsys):
    mock_completed_proc = MagicMock(returncode=1)
    with (
        patch("importlib.util.find_spec", return_value=None),
        patch("shutil.which", return_value="/usr/local/bin/flake8"),
        patch("subprocess.run", return_value=mock_completed_proc) as mock_run,
    ):
        result = check_python_quality.run_optional_linter("flake8", ["."], project_root)
        assert result is False
        mock_run.assert_called_once()
        assert mock_run.call_args[0][0] == ["/usr/local/bin/flake8", "."]
        captured = capsys.readouterr()
        assert "[ERROR]" in captured.err
        assert "flake8" in captured.err


def test_run_optional_linter_present_and_succeeds():
    mock_spec = MagicMock()
    mock_completed_proc = MagicMock(returncode=0)
    with patch("importlib.util.find_spec", return_value=mock_spec):
        with patch("subprocess.run", return_value=mock_completed_proc) as mock_run:
            result = check_python_quality.run_optional_linter(
                "black", ["--check", "."], project_root
            )
            assert result is True
            mock_run.assert_called_once()
            args = mock_run.call_args[0][0]
            assert args[0] == sys.executable
            assert args[1:4] == ["-m", "black", "--check"]


def test_run_optional_linter_present_and_fails(capsys):
    mock_spec = MagicMock()
    mock_completed_proc = MagicMock(returncode=1)
    with patch("importlib.util.find_spec", return_value=mock_spec):
        with patch("subprocess.run", return_value=mock_completed_proc):
            result = check_python_quality.run_optional_linter(
                "mypy", ["."], project_root
            )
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
        assert "--ignore=ualbf-project/tests/test_verify_cert.py" in cmd
        assert "--ignore=tests/test_verify_cert.py" in cmd
        assert cmd[-2:] == ["tests", "paper"]
        captured = capsys.readouterr()
        assert "[WARNING]" in captured.out
        assert "pytest_cov" in captured.out


def test_run_unit_tests_with_pytest_cov_keeps_addopts():
    mock_completed_proc = MagicMock(returncode=0)
    with (
        patch("importlib.util.find_spec", return_value=MagicMock()),
        patch("subprocess.run", return_value=mock_completed_proc) as mock_run,
    ):
        result = check_python_quality.run_unit_tests(project_root)
        assert result is True
        mock_run.assert_called_once()
        cmd = mock_run.call_args[0][0]
        assert cmd == [sys.executable, "-m", "pytest", "tests", "paper"]
        assert "addopts=" not in cmd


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


def _load_black_extend_exclude() -> str:
    repo_root = project_root.parent
    pyproject_path = repo_root / "pyproject.toml"
    with pyproject_path.open("rb") as f:
        config = tomllib.load(f)
    return config["tool"]["black"]["extend-exclude"]


def _load_pre_commit_python_lint_exclude() -> str:
    repo_root = project_root.parent
    pre_commit_path = repo_root / ".pre-commit-config.yaml"
    in_python_lint = False
    for line in pre_commit_path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if stripped.startswith("- id:"):
            in_python_lint = stripped == "- id: python-lint"
            continue
        if in_python_lint and stripped.startswith("exclude:"):
            value = stripped.split(":", 1)[1].strip()
            if len(value) >= 2 and value[0] == value[-1] and value[0] in ("'", '"'):
                return value[1:-1]
            return value
    raise AssertionError(
        "python-lint exclude pattern not found in .pre-commit-config.yaml"
    )


@pytest.mark.parametrize(
    "path",
    [
        "env_util.py",
        "tests/test_env_manifest.py",
        "ualbf-project/env_util.py",
        "ualbf-project/tests/test_env_manifest.py",
    ],
)
def test_black_extend_exclude_does_not_skip_source_files(path):
    pattern = re.compile(_load_black_extend_exclude())
    assert pattern.search(path) is None


@pytest.mark.parametrize(
    "path",
    [
        "env/foo.py",
        "sub/env/foo.py",
        "test_env/bar.py",
        ".venv/baz.py",
        "result",
        ".env",
        "target/x.py",
        "ualbf-project/.lake/pkg.py",
    ],
)
def test_black_extend_exclude_matches_excluded_paths(path):
    pattern = re.compile(_load_black_extend_exclude())
    assert pattern.search(path) is not None


def test_black_extend_exclude_matches_pre_commit_python_lint():
    assert _load_black_extend_exclude() == _load_pre_commit_python_lint_exclude()
