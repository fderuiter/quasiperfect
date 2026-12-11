import re
import tomllib
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent.parent

EXPECTED_EXCLUDED_DIRS = [
    "experimental",
    ".lake",
    "venv",
    ".venv",
    ".direnv",
    "lean-built",
    "result",
    "test-env",
    "test_env",
    "env",
    ".env",
    "target",
]


def _load_pyproject() -> dict:
    pyproject_path = REPO_ROOT / "pyproject.toml"
    with pyproject_path.open("rb") as f:
        return tomllib.load(f)


def _load_pre_commit_hooks() -> dict[str, dict[str, str]]:
    pre_commit_path = REPO_ROOT / ".pre-commit-config.yaml"
    hooks: dict[str, dict[str, str]] = {}
    current_id: str | None = None
    for line in pre_commit_path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if stripped.startswith("- id:"):
            current_id = stripped.split(":", 1)[1].strip()
            hooks[current_id] = {}
            continue
        if current_id is not None and ":" in stripped and not stripped.startswith("#"):
            key, raw_val = stripped.split(":", 1)
            val = raw_val.strip()
            if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
                val = val[1:-1]
            hooks[current_id][key.strip()] = val
    return hooks


def test_flake8_config_removed_and_black_replaced_by_ruff():
    assert not (REPO_ROOT / ".flake8").exists()
    config = _load_pyproject()
    assert "black" not in config.get("tool", {})
    assert "ruff" in config.get("tool", {})


EXPECTED_RUFF_SRC = [
    "ualbf-project",
    "ualbf-project/scripts",
    "ualbf-project/paper",
]

EXPECTED_E402_PER_FILE_IGNORES = {
    "ualbf-project/paper/ingest_cert.py": ["E402"],
    "ualbf-project/rust-engine/run_gui.py": ["E402"],
    "ualbf-project/scripts/export_lean_specs.py": ["E402"],
    "ualbf-project/scripts/validate_docs.py": ["E402"],
    "ualbf-project/scripts/validate_paper.py": ["E402"],
    "ualbf-project/scripts/verify_paper_sync.py": ["E402"],
}


def test_ruff_rules_and_excludes_match_requirements():
    config = _load_pyproject()
    ruff_cfg = config["tool"]["ruff"]
    assert ruff_cfg["src"] == EXPECTED_RUFF_SRC
    assert ruff_cfg["extend-exclude"] == EXPECTED_EXCLUDED_DIRS

    lint_cfg = ruff_cfg["lint"]
    assert lint_cfg["select"] == ["E", "F", "W", "B", "UP", "SIM", "I", "RUF100"]
    assert lint_cfg["ignore"] == ["E501", "E203"]
    assert "E402" not in lint_cfg["ignore"]

    per_file = lint_cfg["per-file-ignores"]
    assert per_file == EXPECTED_E402_PER_FILE_IGNORES, (
        "Expected explicit E402 per-file ignores only for path-bootstrapping CLI scripts"
    )
    for path_key, codes in per_file.items():
        assert codes == ["E402"], f"Unexpected per-file ignore for {path_key}: {codes}"
        assert (REPO_ROOT / path_key).exists(), (
            f"Per-file ignore target missing: {path_key}"
        )


def test_mypy_strict_options_and_excludes():
    config = _load_pyproject()
    mypy_cfg = config["tool"]["mypy"]
    assert mypy_cfg["check_untyped_defs"] is True
    assert mypy_cfg["warn_unused_ignores"] is True
    assert mypy_cfg["warn_redundant_casts"] is True
    assert mypy_cfg.get("disallow_untyped_defs") is not True
    assert len(mypy_cfg["exclude"]) == len(EXPECTED_EXCLUDED_DIRS)


def test_mypy_strict_overrides_cover_all_core_modules_and_packages():
    config = _load_pyproject()
    setuptools_cfg = config["tool"]["setuptools"]
    mypy_cfg = config["tool"]["mypy"]

    strict_modules: set[str] = set()
    for override in mypy_cfg.get("overrides", []):
        if override.get("disallow_untyped_defs") is True:
            mod_spec = override.get("module", [])
            if isinstance(mod_spec, str):
                strict_modules.add(mod_spec)
            else:
                strict_modules.update(mod_spec)

    expected_core_modules = set(setuptools_cfg["py-modules"])
    expected_core_packages = set(setuptools_cfg["packages"])
    expected_strict_scripts = {
        "validate_docs",
        "export_lean_specs",
        "verify_metadata",
        "verify_paper_sync",
    }

    missing_modules = sorted(expected_core_modules - strict_modules)
    assert not missing_modules, (
        f"Core py-modules missing from mypy disallow_untyped_defs overrides: {missing_modules}"
    )

    missing_packages = sorted(
        entry
        for pkg in expected_core_packages
        for entry in (pkg, f"{pkg}.*")
        if entry not in strict_modules
    )
    assert not missing_packages, (
        f"Core packages missing from mypy disallow_untyped_defs overrides: {missing_packages}"
    )

    missing_scripts = sorted(expected_strict_scripts - strict_modules)
    assert not missing_scripts, (
        f"Enrolled strict scripts missing from mypy disallow_untyped_defs overrides: {missing_scripts}"
    )

    assert "tests" not in strict_modules
    assert "tests.*" not in strict_modules
    assert "test_ingest_cert" not in strict_modules


@pytest.mark.parametrize(
    "path",
    [
        "env_util.py",
        "tests/test_env_manifest.py",
        "ualbf-project/env_util.py",
        "ualbf-project/tests/test_env_manifest.py",
    ],
)
def test_pre_commit_python_exclude_does_not_skip_source_files(path):
    hooks = _load_pre_commit_hooks()
    pattern = re.compile(hooks["python-lint"]["exclude"])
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
def test_pre_commit_python_exclude_matches_excluded_paths(path):
    hooks = _load_pre_commit_hooks()
    pattern = re.compile(hooks["python-lint"]["exclude"])
    assert pattern.search(path) is not None


def test_pre_commit_hooks_parity_with_pyproject_and_ci():
    hooks = _load_pre_commit_hooks()
    expected_exclude = (
        "(^|/)(experimental|\\.lake|venv|\\.venv|\\.direnv|lean-built|"
        "result|test-env|test_env|env|\\.env|target)(/|$)"
    )
    assert hooks["python-lint"]["exclude"] == expected_exclude
    assert hooks["python-mypy"]["exclude"] == expected_exclude

    for hook_id in (
        "python-lint",
        "python-mypy",
        "verify-metadata",
        "validate-docs",
        "validate-tuning-guide",
        "rust-clippy",
    ):
        assert hook_id in hooks, (
            f"Missing expected hook '{hook_id}' in .pre-commit-config.yaml"
        )

    assert hooks["rust-clippy"]["stages"] == "[pre-push]"
