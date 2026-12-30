"""Tests for ualbf-project/scripts/check-code-quality.sh."""

from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

SCRIPT_PATH = (
    Path(__file__).resolve().parent.parent / "scripts" / "check-code-quality.sh"
)
ROOT_AGGREGATOR_FILES = (
    "NumberTheory.lean",
    "Quasiperfect.lean",
    "QuasiperfectCerts.lean",
    "Search.lean",
)
LEAN_SUBDIRS = (
    "NumberTheory",
    "Quasiperfect",
    "QuasiperfectCerts",
    "Search",
)


def _create_clean_lean_tree(root: Path) -> Path:
    """Create a minimal valid Lean tree containing all four root files and subdirs."""
    root.mkdir(parents=True, exist_ok=True)
    for root_file in ROOT_AGGREGATOR_FILES:
        module_name = root_file.removesuffix(".lean")
        (root / root_file).write_text(f"import {module_name}.Basic\n", encoding="utf-8")

    for subdir in LEAN_SUBDIRS:
        subdir_path = root / subdir
        subdir_path.mkdir(parents=True, exist_ok=True)
        (subdir_path / "Basic.lean").write_text(
            f"namespace {subdir}\ndef ok : Nat := 1\nend {subdir}\n",
            encoding="utf-8",
        )

    return root


def _run_quality_check(
    target_root: str | None = None,
) -> subprocess.CompletedProcess[str]:
    cmd = [str(SCRIPT_PATH)]
    if target_root is not None:
        cmd.append(target_root)
    return subprocess.run(cmd, capture_output=True, text=True, check=False)


def test_clean_fixture_passes_with_and_without_trailing_slash(tmp_path: Path) -> None:
    fixture_root = _create_clean_lean_tree(tmp_path / "repo")

    res_no_slash = _run_quality_check(str(fixture_root))
    assert res_no_slash.returncode == 0, res_no_slash.stdout + res_no_slash.stderr
    assert "PASSED" in res_no_slash.stdout

    res_with_slash = _run_quality_check(f"{fixture_root}/")
    assert res_with_slash.returncode == 0, res_with_slash.stdout + res_with_slash.stderr
    assert "PASSED" in res_with_slash.stdout


@pytest.mark.parametrize("root_file", ROOT_AGGREGATOR_FILES)
def test_prompt_tag_violation_in_each_root_aggregator_file(
    tmp_path: Path, root_file: str
) -> None:
    fixture_root = _create_clean_lean_tree(tmp_path / "repo")
    target_file = fixture_root / root_file
    target_file.write_text(
        target_file.read_text(encoding="utf-8") + "-- breakdown tag 5a\n",
        encoding="utf-8",
    )

    result = _run_quality_check(str(fixture_root))
    assert result.returncode == 1
    assert "[QUALITY ERROR] Prompt artifact/breakdown tag detected" in result.stdout
    assert root_file in result.stdout


def test_tactic_macro_violation_in_root_aggregator_file(tmp_path: Path) -> None:
    fixture_root = _create_clean_lean_tree(tmp_path / "repo")
    target_file = fixture_root / "Quasiperfect.lean"
    target_file.write_text(
        target_file.read_text(encoding="utf-8")
        + 'macro "my_custom_tac" : tactic => `(tactic| trivial)\n',
        encoding="utf-8",
    )

    result = _run_quality_check(str(fixture_root))
    assert result.returncode == 1
    assert "[QUALITY ERROR] Tactic macro definition detected" in result.stdout
    assert "Quasiperfect.lean" in result.stdout


@pytest.mark.parametrize("subdir", ("NumberTheory", "Quasiperfect", "Search"))
def test_500_loc_limit_applies_to_non_cert_subdirs(tmp_path: Path, subdir: str) -> None:
    fixture_root = _create_clean_lean_tree(tmp_path / "repo")
    long_body = "-- filler line\n" * 505

    # Root aggregators and Layer 3 certificate shards over 500 LOC remain allowed
    (fixture_root / "NumberTheory.lean").write_text(long_body, encoding="utf-8")
    (fixture_root / "QuasiperfectCerts" / "Large.lean").write_text(
        long_body, encoding="utf-8"
    )
    res_allowed = _run_quality_check(f"{fixture_root}/")
    assert res_allowed.returncode == 0, res_allowed.stdout + res_allowed.stderr

    # Files over 500 LOC under NumberTheory/, Quasiperfect/, or Search/ must fail
    (fixture_root / subdir / "Large.lean").write_text(long_body, encoding="utf-8")
    res_blocked = _run_quality_check(f"{fixture_root}/")
    assert res_blocked.returncode == 1
    assert "[QUALITY ERROR] Lean module exceeds 500 LOC" in res_blocked.stdout
    assert f"{subdir}/Large.lean" in res_blocked.stdout


@pytest.mark.parametrize(
    "bad_import",
    ("import Mathlib\n", "import Mathlib.Tactic\n", "import Mathlib.Tactic -- note\n"),
)
def test_umbrella_mathlib_imports_blocked(tmp_path: Path, bad_import: str) -> None:
    fixture_root = _create_clean_lean_tree(tmp_path / "repo")
    (fixture_root / "Quasiperfect" / "Targeted.lean").write_text(
        "import Mathlib.Tactic.Ring\nimport Mathlib.Data.Nat.Prime.Basic\n",
        encoding="utf-8",
    )
    res_ok = _run_quality_check(str(fixture_root))
    assert res_ok.returncode == 0, res_ok.stdout + res_ok.stderr

    (fixture_root / "Quasiperfect" / "BadImport.lean").write_text(
        bad_import, encoding="utf-8"
    )
    res_blocked = _run_quality_check(str(fixture_root))
    assert res_blocked.returncode == 1
    assert "[QUALITY ERROR] Umbrella Mathlib import detected" in res_blocked.stdout
    assert "Quasiperfect/BadImport.lean" in res_blocked.stdout


def test_missing_root_aggregator_file_fails_closed(tmp_path: Path) -> None:
    fixture_root = _create_clean_lean_tree(tmp_path / "repo")
    (fixture_root / "Search.lean").unlink()

    result = _run_quality_check(str(fixture_root))
    assert result.returncode != 0


def test_no_argument_invocation_against_real_repo_root() -> None:
    result = _run_quality_check()
    assert result.returncode == 0, result.stdout + result.stderr
    assert "PASSED" in result.stdout
