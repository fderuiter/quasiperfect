import re
import tomllib
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent.parent


def _load_black_extend_exclude() -> str:
    pyproject_path = REPO_ROOT / "pyproject.toml"
    with pyproject_path.open("rb") as f:
        config = tomllib.load(f)
    return config["tool"]["black"]["extend-exclude"]


def _load_pre_commit_python_lint_exclude() -> str:
    pre_commit_path = REPO_ROOT / ".pre-commit-config.yaml"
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
