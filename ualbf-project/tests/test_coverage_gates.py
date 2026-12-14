import tomllib
from pathlib import Path

import pytest

import check_coverage_gates

PROJECT_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = PROJECT_ROOT.parent
SCRIPTS_DIR = PROJECT_ROOT / "scripts"


def _make_rust_summary(entries: list[tuple[str, int, int]]) -> dict:
    """Build a cargo llvm-cov --json --summary-only payload."""
    files = []
    for filename, covered, total in entries:
        pct = (100.0 * covered / total) if total else 100.0
        files.append(
            {
                "filename": f"/app/quasiperfect/ualbf-project/{filename}",
                "summary": {
                    "functions": {
                        "count": total,
                        "covered": covered,
                        "percent": pct,
                    }
                },
            }
        )
    return {"data": [{"files": files}]}


def _write_cobertura_xml(path: Path, entries: list[tuple[str, int, int]]) -> Path:
    """Write a synthetic Cobertura XML report with exact covered/total line counts."""
    classes_xml = []
    for filename, covered, total in entries:
        line_tags = []
        for idx in range(1, total + 1):
            hits = 1 if idx <= covered else 0
            line_tags.append(f'<line number="{idx}" hits="{hits}"/>')
        rate = (covered / total) if total else 1.0
        classes_xml.append(
            f'<class name="{Path(filename).name}" filename="{filename}" '
            f'line-rate="{rate:.4f}"><lines>{"".join(line_tags)}</lines></class>'
        )
    xml_body = (
        '<?xml version="1.0" ?>'
        '<coverage version="7.0"><packages><package name="."><classes>'
        + "".join(classes_xml)
        + "</classes></package></packages></coverage>"
    )
    path.write_text(xml_body, encoding="utf-8")
    return path


def _baseline_python_entries() -> list[tuple[str, int, int]]:
    return [
        ("cert_util.py", 595, 690),
        ("cli_util.py", 180, 200),
        ("manifest_util.py", 180, 200),
        ("scripts/auto_merge_policy.py", 92, 96),
        ("scripts/check_action_pins.py", 107, 116),
        ("scripts/check_coverage_gates.py", 95, 100),
        ("scripts/check_literals.py", 67, 77),
        ("scripts/check_python_quality.py", 102, 114),
        ("scripts/check_readme_humanization.py", 125, 135),
        ("scripts/classify_ci_paths.py", 147, 150),
        ("scripts/materialize_manifests.py", 120, 140),
        ("scripts/parse_latex_log.py", 68, 150),
        ("scripts/validate_paper.py", 180, 189),
        ("scripts/verify_paper_sync.py", 130, 192),
    ]


# ---------------------------------------------------------------------------
# Configuration guard tests
# ---------------------------------------------------------------------------


def test_pyproject_python_omit_list_excludes_no_hand_written_source_files():
    pyproject_path = REPO_ROOT / "pyproject.toml"
    with pyproject_path.open("rb") as f:
        config = tomllib.load(f)

    omit_patterns = config["tool"]["coverage"]["run"]["omit"]
    ratchet_cfg = check_coverage_gates.load_ratchet_config()
    allowed_omits = set(ratchet_cfg["python"]["allowed_omit_patterns"])

    assert set(omit_patterns) == allowed_omits, (
        f"[tool.coverage.run] omit must only contain {sorted(allowed_omits)}, "
        f"found {omit_patterns}"
    )

    for forbidden in ("scripts", "cert_util.py", "reference_search.py"):
        assert not any(forbidden in pat for pat in omit_patterns), (
            f"Hand-written source pattern '{forbidden}' must not appear in omit: {omit_patterns}"
        )


def test_ratchet_config_tracks_all_active_scripts():
    cfg = check_coverage_gates.load_ratchet_config()
    assert cfg["python"]["core_min_line_percent"] >= 80.0

    actual_scripts = sorted(
        f"scripts/{p.name}" for p in (PROJECT_ROOT / "scripts").glob("*.py")
    )
    tracked_py = set(cfg["python"]["ratchet_files"])
    for script_rel in actual_scripts:
        assert script_rel in tracked_py, (
            f"Missing script in ratchet config: {script_rel}"
        )


# ---------------------------------------------------------------------------
# Python tiered gate tests
# ---------------------------------------------------------------------------


def test_python_tiered_gate_passes_at_baseline(tmp_path):
    xml_path = _write_cobertura_xml(
        tmp_path / "coverage.xml", _baseline_python_entries()
    )
    result = check_coverage_gates.evaluate_python_coverage_xml(
        xml_path, project_root=PROJECT_ROOT
    )
    assert result.passed is True
    assert result.violations == ()
    assert result.core_percent >= 80.0
    assert result.ratchet_percent >= 65.0


@pytest.mark.parametrize(
    ("target_file", "dropped_covered", "total"),
    [
        ("scripts/validate_paper.py", 40, 189),
        ("scripts/check_literals.py", 20, 77),
    ],
)
def test_python_simulated_coverage_drop_fails_gate(
    tmp_path, target_file, dropped_covered, total
):
    entries = [
        (f, dropped_covered, total) if f == target_file else (f, cov, tot)
        for f, cov, tot in _baseline_python_entries()
    ]
    xml_path = _write_cobertura_xml(tmp_path / "coverage.xml", entries)
    result = check_coverage_gates.evaluate_python_coverage_xml(
        xml_path, project_root=PROJECT_ROOT
    )
    assert result.passed is False
    assert any(target_file in v for v in result.violations)


def test_python_core_drop_below_80_fails_gate(tmp_path):
    entries = [
        (f, 100, 690) if f == "cert_util.py" else (f, cov, tot)
        for f, cov, tot in _baseline_python_entries()
    ]
    xml_path = _write_cobertura_xml(tmp_path / "coverage.xml", entries)
    result = check_coverage_gates.evaluate_python_coverage_xml(
        xml_path, project_root=PROJECT_ROOT
    )
    assert result.passed is False
    assert any("Core tier line coverage" in v for v in result.violations)


def test_python_new_script_automatically_enters_active_tier(tmp_path):
    entries = _baseline_python_entries() + [
        ("scripts/brand_new_untested_script.py", 0, 700),
    ]
    xml_path = _write_cobertura_xml(tmp_path / "coverage.xml", entries)
    result = check_coverage_gates.evaluate_python_coverage_xml(
        xml_path, project_root=PROJECT_ROOT
    )
    assert result.passed is False
    assert any("Ratchet tier aggregate line coverage" in v for v in result.violations)


def test_cli_main_python(tmp_path, capsys):
    py_xml = _write_cobertura_xml(tmp_path / "coverage.xml", _baseline_python_entries())
    assert check_coverage_gates.main(["--python-xml", str(py_xml)]) == 0
    assert (
        "[PASS] All Python tiered coverage gates satisfied." in capsys.readouterr().out
    )
