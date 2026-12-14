import json
import re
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


def _baseline_rust_entries() -> list[tuple[str, int, int]]:
    return [
        ("rust-engine/src/backbone.rs", 21, 21),
        ("rust-engine/src/dfs_tree/eval.rs", 220, 250),
        ("rust-engine/src/policy/validate.rs", 57, 63),
        ("verification-lib/src/lib.rs", 60, 90),
        ("rust-engine/src/distributed/controller.rs", 112, 140),
        ("rust-engine/src/distributed/worker.rs", 66, 82),
        ("rust-engine/src/main.rs", 36, 55),
        ("verification-lib/src/bin/verification_cli.rs", 9, 9),
    ]


def _baseline_python_entries() -> list[tuple[str, int, int]]:
    return [
        ("auditor.py", 1075, 1280),
        ("cert_util.py", 595, 690),
        ("verify_metadata.py", 476, 571),
        ("rust-engine/run_gui.py", 148, 150),
        ("scripts/auto_merge_policy.py", 92, 96),
        ("scripts/check_action_pins.py", 107, 116),
        ("scripts/check_cert_axioms.py", 48, 55),
        ("scripts/check_coverage_gates.py", 95, 100),
        ("scripts/check_literals.py", 67, 77),
        ("scripts/check_python_quality.py", 102, 114),
        ("scripts/check_readme_humanization.py", 125, 135),
        ("scripts/classify_ci_paths.py", 147, 150),
        ("scripts/export_lean_specs.py", 18, 22),
        ("scripts/materialize_manifests.py", 120, 140),
        ("scripts/parse_latex_log.py", 68, 150),
        ("scripts/refresh_tcb_hashes.py", 27, 29),
        ("scripts/sync_active_file_indices.py", 62, 68),
        ("scripts/validate_docs.py", 22, 26),
        ("scripts/validate_paper.py", 180, 189),
        ("scripts/validate_tuning_guide.py", 73, 87),
        ("scripts/verify_paper_sync.py", 130, 192),
    ]


# ---------------------------------------------------------------------------
# Configuration guard tests (Requirement 7)
# ---------------------------------------------------------------------------


def test_makefile_rust_ignore_regex_only_excludes_generated_files():
    makefile_text = (PROJECT_ROOT / "Makefile").read_text(encoding="utf-8")

    # Extract RUST_COV_IGNORE_REGEX definition and verify no forbidden tokens exist
    match = re.search(r"^RUST_COV_IGNORE_REGEX\s*:?=\s*(.+)$", makefile_text, re.M)
    assert match is not None, "Makefile must define RUST_COV_IGNORE_REGEX"
    raw_regex = match.group(1).strip().replace("$$", "$")
    compiled = re.compile(raw_regex)

    # Generated files MUST match
    for gen_file in (
        "rust-engine/src/ffi_generated.rs",
        "rust-engine/src/schema_generated.rs",
    ):
        assert compiled.search(gen_file) is not None, f"Must ignore {gen_file}"

    # Hand-written Rust source files MUST NOT match
    hand_written_rust_files = [
        p.relative_to(PROJECT_ROOT).as_posix()
        for p in sorted(PROJECT_ROOT.rglob("*.rs"))
        if "/target/" not in f"/{p.as_posix()}/"
        and p.name not in ("ffi_generated.rs", "schema_generated.rs")
    ]
    assert len(hand_written_rust_files) > 0
    for rel_path in hand_written_rust_files:
        assert compiled.search(rel_path) is None, (
            f"Hand-written Rust source '{rel_path}' must not be ignored by "
            f"RUST_COV_IGNORE_REGEX ({raw_regex!r})"
        )

    # Ensure no other inline --ignore-filename-regex bypasses RUST_COV_IGNORE_REGEX
    for inline in re.findall(r"--ignore-filename-regex\s+(\S+)", makefile_text):
        assert inline == '"$(RUST_COV_IGNORE_REGEX)"', (
            f"Unexpected inline --ignore-filename-regex in Makefile: {inline}"
        )

    # Verify verification_cli is exercised with the cli feature and coverage.xml is emitted
    assert "cargo llvm-cov --no-report --workspace" in makefile_text
    assert (
        "cargo llvm-cov --no-report -p verification-lib --features cli,signing"
        in makefile_text
    )
    assert "--cobertura --output-path coverage.xml" in makefile_text
    assert "scripts/check_coverage_gates.py --rust-summary" in makefile_text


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

    for forbidden in ("scripts", "run_gui.py", "auditor.py", "verify_cert.py"):
        assert not any(forbidden in pat for pat in omit_patterns), (
            f"Hand-written source pattern '{forbidden}' must not appear in omit: {omit_patterns}"
        )


def test_ratchet_config_tracks_all_active_scripts_and_rust_ratchet_modules():
    cfg = check_coverage_gates.load_ratchet_config()
    assert cfg["rust"]["core_min_function_percent"] >= 80.0
    assert cfg["python"]["core_min_line_percent"] >= 80.0

    for rust_file in (
        "rust-engine/src/distributed/controller.rs",
        "rust-engine/src/distributed/worker.rs",
        "rust-engine/src/main.rs",
        "verification-lib/src/bin/verification_cli.rs",
    ):
        assert rust_file in cfg["rust"]["ratchet_files"]
        assert (PROJECT_ROOT / rust_file).exists()

    actual_scripts = sorted(
        f"scripts/{p.name}" for p in (PROJECT_ROOT / "scripts").glob("*.py")
    )
    tracked_py = set(cfg["python"]["ratchet_files"])
    assert "rust-engine/run_gui.py" in tracked_py
    for script_rel in actual_scripts:
        assert script_rel in tracked_py, (
            f"Missing script in ratchet config: {script_rel}"
        )


# ---------------------------------------------------------------------------
# Rust tiered gate tests
# ---------------------------------------------------------------------------


def test_rust_tiered_gate_passes_at_baseline():
    payload = _make_rust_summary(_baseline_rust_entries())
    result = check_coverage_gates.evaluate_rust_coverage_summary(
        payload, project_root=PROJECT_ROOT
    )
    assert result.passed is True
    assert result.violations == ()
    assert result.core_percent >= 80.0
    assert result.ratchet_percent >= 64.0


@pytest.mark.parametrize(
    ("target_file", "dropped_covered", "total"),
    [
        ("rust-engine/src/distributed/controller.rs", 70, 140),
        ("rust-engine/src/distributed/worker.rs", 40, 82),
        ("rust-engine/src/main.rs", 30, 55),
        ("verification-lib/src/bin/verification_cli.rs", 8, 9),
    ],
)
def test_rust_simulated_coverage_drop_fails_gate(target_file, dropped_covered, total):
    entries = [
        (f, dropped_covered, total) if f == target_file else (f, cov, tot)
        for f, cov, tot in _baseline_rust_entries()
    ]
    payload = _make_rust_summary(entries)
    result = check_coverage_gates.evaluate_rust_coverage_summary(
        payload, project_root=PROJECT_ROOT
    )
    assert result.passed is False
    assert any(target_file in v for v in result.violations)


def test_rust_core_drop_below_80_fails_gate():
    entries = [
        (f, 50, 250) if f == "rust-engine/src/dfs_tree/eval.rs" else (f, cov, tot)
        for f, cov, tot in _baseline_rust_entries()
    ]
    payload = _make_rust_summary(entries)
    result = check_coverage_gates.evaluate_rust_coverage_summary(
        payload, project_root=PROJECT_ROOT
    )
    assert result.passed is False
    assert any("Core tier function coverage" in v for v in result.violations)


def test_rust_missing_ratchet_file_fails_closed():
    entries = [
        e
        for e in _baseline_rust_entries()
        if e[0] != "verification-lib/src/bin/verification_cli.rs"
    ]
    payload = _make_rust_summary(entries)
    result = check_coverage_gates.evaluate_rust_coverage_summary(
        payload, project_root=PROJECT_ROOT
    )
    assert result.passed is False
    assert any("verification_cli.rs" in v and "missing" in v for v in result.violations)


def test_rust_new_binary_automatically_enters_core_tier():
    entries = _baseline_rust_entries() + [
        ("verification-lib/src/bin/new_tool.rs", 0, 200),
    ]
    payload = _make_rust_summary(entries)
    result = check_coverage_gates.evaluate_rust_coverage_summary(
        payload, project_root=PROJECT_ROOT
    )
    assert result.passed is False
    assert any("Core tier function coverage" in v for v in result.violations)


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
        ("scripts/export_lean_specs.py", 40, 581),
        ("rust-engine/run_gui.py", 130, 150),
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
        (f, 100, 1280) if f == "auditor.py" else (f, cov, tot)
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


def test_cli_main_rust_and_python(tmp_path, capsys):
    rust_json = tmp_path / "rust.json"
    rust_json.write_text(
        json.dumps(_make_rust_summary(_baseline_rust_entries())), encoding="utf-8"
    )
    assert check_coverage_gates.main(["--rust-summary", str(rust_json)]) == 0
    assert "[PASS] All Rust tiered coverage gates satisfied." in capsys.readouterr().out

    py_xml = _write_cobertura_xml(tmp_path / "coverage.xml", _baseline_python_entries())
    assert check_coverage_gates.main(["--python-xml", str(py_xml)]) == 0
    assert (
        "[PASS] All Python tiered coverage gates satisfied." in capsys.readouterr().out
    )

    # Empty stdin fails closed
    empty_json = tmp_path / "empty.json"
    empty_json.write_text("   ", encoding="utf-8")
    assert check_coverage_gates.main(["--rust-summary", str(empty_json)]) == 1
    assert "[ERROR]" in capsys.readouterr().err
