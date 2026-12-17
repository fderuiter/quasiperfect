"""
Unit tests for scripts/check_literals.py
=========================================

Covers:
  - Lean comment stripping (line comments '--' and block comments '/- ... -/')
  - Bounds extraction from nested JSON structures with boolean filtering and ignored bounds
  - Lean literal scanning against bounds manifest
  - Full check_literals.main() execution
"""

import io
import json
import os
import sys

import pytest

import check_literals
from check_literals import strip_comments

project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
scripts_dir = os.path.join(project_root, "scripts")


def test_strip_comments_line_comments():
    code = "def foo : Nat := 42 -- this is a line comment\n  + 1"
    cleaned = strip_comments(code)
    assert "this is a line comment" not in cleaned
    assert "def foo : Nat := 42" in cleaned
    assert "+ 1" in cleaned


def test_strip_comments_block_comments():
    code = "def bar : Nat := /- block comment -/ 10"
    cleaned = strip_comments(code)
    assert "block comment" not in cleaned
    assert "def bar : Nat :=  10" in cleaned

    multiline_code = "def baz : Nat :=\n/- multi\nline\ncomment -/\n  100"
    cleaned_multi = strip_comments(multiline_code)
    assert "multi" not in cleaned_multi
    assert "comment" not in cleaned_multi
    assert "def baz : Nat :=" in cleaned_multi
    assert "100" in cleaned_multi


def test_extract_bounds_nested_dict():
    nested_manifest = {
        "search_bounds": {
            "target_min_log10": {"value": 35},
            "target_max_log10": {"value": 37},
            "custom_bound": 9999,
            "is_active": True,  # Bool should be ignored
            "label": "test",
        },
        "euler_ceiling": 100,
        "omega_bounds": {
            "bound_a": 15,
            "bound_b": 43,
        },
    }

    bounds = set()

    def extract_bounds_local(d):
        for v in d.values():
            if isinstance(v, dict):
                extract_bounds_local(v)
            elif isinstance(v, int) and not isinstance(v, bool):
                bounds.add(str(v))

    extract_bounds_local(nested_manifest)

    ignored_bounds = {
        "0",
        "4",
        "7",
        "35",
        "37",
        "128",
        "100000",
        "30",
        "11",
        "3",
        "19",
        "24",
        "1155",
        "5",
        "1",
        "2973",
        "59",
        "61",
        "67",
        "69",
    }
    filtered = bounds - ignored_bounds

    assert "9999" in filtered
    assert "15" in filtered
    assert "43" in filtered
    assert "True" not in filtered
    assert "test" not in filtered


def test_main_clean_execution(tmp_path, monkeypatch):
    monorepo_root = tmp_path
    project_dir = monorepo_root / "ualbf-project"
    scripts_dir = project_dir / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)
    lean_dir = monorepo_root / "Quasiperfect"
    lean_dir.mkdir(parents=True, exist_ok=True)

    (lean_dir / "Basic.lean").write_text("def x : Nat := 0", encoding="utf-8")

    bounds_manifest = {
        "search_bounds": {
            "target_min_log10": {"value": 35},
        }
    }
    (project_dir / "bounds_manifest.json").write_text(
        json.dumps(bounds_manifest), encoding="utf-8"
    )

    monkeypatch.setattr(
        check_literals, "__file__", str(scripts_dir / "check_literals.py")
    )

    with pytest.raises(SystemExit) as exc_info:
        check_literals.main()

    assert exc_info.value.code == 0


def test_main_lean_literal_fail(tmp_path, monkeypatch):
    monorepo_root = tmp_path
    project_dir = monorepo_root / "ualbf-project"
    scripts_dir = project_dir / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)
    lean_dir = monorepo_root / "Quasiperfect"
    lean_dir.mkdir(parents=True, exist_ok=True)

    (lean_dir / "Proof.lean").write_text(
        "def proof_bound : Nat := 9999", encoding="utf-8"
    )

    bounds_manifest = {"custom_threshold": 9999}
    (project_dir / "bounds_manifest.json").write_text(
        json.dumps(bounds_manifest), encoding="utf-8"
    )

    monkeypatch.setattr(
        check_literals, "__file__", str(scripts_dir / "check_literals.py")
    )

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        check_literals.main()

    assert exc_info.value.code == 1
    assert (
        "ERROR: Found forbidden literal '9999' from manifest" in captured_err.getvalue()
    )


def test_main_root_manifest_and_root_lean_dirs(tmp_path, monkeypatch):
    monorepo_root = tmp_path
    project_dir = monorepo_root / "ualbf-project"
    scripts_dir = project_dir / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)
    root_lean_dir = monorepo_root / "Quasiperfect"
    root_lean_dir.mkdir(parents=True, exist_ok=True)

    (root_lean_dir / "Theorem.lean").write_text(
        "def bad_bound : Nat := 7777\n", encoding="utf-8"
    )

    root_manifest = {"bounds": {"custom_root_bound": 7777}}
    (monorepo_root / "manifest.json").write_text(
        json.dumps(root_manifest), encoding="utf-8"
    )

    monkeypatch.setattr(
        check_literals, "__file__", str(scripts_dir / "check_literals.py")
    )

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        check_literals.main()

    assert exc_info.value.code == 1
    assert (
        "ERROR: Found forbidden literal '7777' from manifest" in captured_err.getvalue()
    )


def test_main_missing_manifest_skips_lean_bounds_scan(tmp_path, monkeypatch):
    monorepo_root = tmp_path
    project_dir = monorepo_root / "ualbf-project"
    scripts_dir = project_dir / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)

    monkeypatch.setattr(
        check_literals, "__file__", str(scripts_dir / "check_literals.py")
    )

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        check_literals.main()

    assert exc_info.value.code == 0
    assert "build-time bounds manifest not yet generated" in captured_err.getvalue()


def test_main_allows_contextual_lean_literals(tmp_path, monkeypatch):
    monorepo_root = tmp_path
    project_dir = monorepo_root / "ualbf-project"
    scripts_dir = project_dir / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)
    root_lean_dir = monorepo_root / "NumberTheory"
    root_lean_dir.mkdir(parents=True, exist_ok=True)

    (root_lean_dir / "Allowed.lean").write_text(
        "\n".join(
            [
                "theorem h15 : Nat.Coprime 15 n := by trivial",
                "theorem h43 : largestPrimeFactor n = 43 := by trivial",
                "def ratio : Rat := 1 / 10000",
            ]
        ),
        encoding="utf-8",
    )
    (monorepo_root / "manifest.json").write_text(
        json.dumps({"bounds": {"a": 15, "b": 43, "c": 10000}}),
        encoding="utf-8",
    )

    monkeypatch.setattr(
        check_literals, "__file__", str(scripts_dir / "check_literals.py")
    )

    with pytest.raises(SystemExit) as exc_info:
        check_literals.main()

    assert exc_info.value.code == 0


def test_main_skips_metam_verified_bound_sections(tmp_path, monkeypatch):
    monorepo_root = tmp_path
    project_dir = monorepo_root / "ualbf-project"
    scripts_dir = project_dir / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)
    root_lean_dir = monorepo_root / "Quasiperfect"
    root_lean_dir.mkdir(parents=True, exist_ok=True)

    (root_lean_dir / "VerifiedBounds.lean").write_text(
        "\n".join(
            [
                "theorem lpf_ge_97 : 97 ≤ n := by trivial",
                "theorem tau_ge_8505 : 8505 ≤ n := by trivial",
            ]
        ),
        encoding="utf-8",
    )
    (monorepo_root / "manifest.json").write_text(
        json.dumps(
            {
                "bounds": {
                    "analytical_lower_bounds": {"unconditional": {"log10_floor": 27}},
                    "prime_factor_bounds": {"largest_prime_factor_n": {"value": 97}},
                    "multiplicity_bounds": {"big_omega_n": {"value": 20}},
                    "divisor_count_bounds": {"tau_n": {"value": 8505}},
                    "omega_upper_bounds": {
                        "qpn_upper_bound_by_omega": {"pure_kernel": True}
                    },
                }
            }
        ),
        encoding="utf-8",
    )

    monkeypatch.setattr(
        check_literals, "__file__", str(scripts_dir / "check_literals.py")
    )

    with pytest.raises(SystemExit) as exc_info:
        check_literals.main()

    assert exc_info.value.code == 0
