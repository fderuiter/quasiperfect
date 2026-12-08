#!/usr/bin/env python3
"""
UALBF Tiered Coverage Gate & Ratchet Baseline Enforcer
======================================================

Enforces two-tier coverage gates for both Rust (cargo llvm-cov JSON summary)
and Python (Cobertura XML from pytest-cov):

- Core tier: Preserves the 80% minimum threshold on all core Rust crates
  (function coverage) and core Python modules (line/statement coverage).
  Newly added Rust binaries or non-script Python modules enter this tier
  by default.
- Ratchet tier: Protects previously excluded active modules (distributed.rs,
  main.rs, verification_cli.rs, scripts/*.py, rust-engine/run_gui.py) with
  both an active-tier aggregate floor and per-file ratchet baselines. Newly
  added scripts under scripts/ are included in the active tier by default.
  Missing expected ratchet files fail closed.
"""

import argparse
import json
import sys
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class FileCoverage:
    """Normalized coverage counts for a single source file."""

    path: str
    covered: int
    total: int

    @property
    def percent(self) -> float:
        if self.total == 0:
            return 100.0
        return (100.0 * self.covered) / self.total


@dataclass(frozen=True)
class GateResult:
    """Outcome of a tiered coverage gate evaluation."""

    passed: bool
    core_percent: float
    core_covered: int
    core_total: int
    ratchet_percent: float
    ratchet_covered: int
    ratchet_total: int
    violations: tuple[str, ...]
    measured_files: tuple[FileCoverage, ...]


def resolve_project_root() -> Path:
    """Resolve the ualbf-project directory."""
    return Path(__file__).resolve().parent.parent


def load_ratchet_config(config_path: Path | None = None) -> dict[str, Any]:
    """Load the tiered coverage ratchet configuration JSON."""
    path = config_path or (resolve_project_root() / "coverage_ratchet.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path}")
    return data


def normalize_rel_path(raw_path: str, project_root: Path) -> str:
    """Normalize a coverage file path to a POSIX path relative to ualbf-project/."""
    cleaned = raw_path.replace("\\", "/")
    root_posix = project_root.resolve().as_posix().rstrip("/")
    if cleaned.startswith(root_posix + "/"):
        return cleaned[len(root_posix) + 1 :]
    marker = "/ualbf-project/"
    if marker in cleaned:
        return cleaned.split(marker, 1)[1]
    if cleaned.startswith("ualbf-project/"):
        return cleaned[len("ualbf-project/") :]
    if cleaned.startswith("./"):
        return cleaned[2:]
    return cleaned


def _evaluate_tiers(
    files: list[FileCoverage],
    core_min: float,
    ratchet_tier_min: float,
    ratchet_files: dict[str, float],
    ratchet_prefixes: tuple[str, ...] = (),
    ratchet_exact_files: frozenset[str] = frozenset(),
    metric_label: str = "coverage",
) -> GateResult:
    """Partition files into core vs ratchet tiers and check all floors."""
    by_path: dict[str, FileCoverage] = {}
    for entry in files:
        if entry.path in by_path:
            prev = by_path[entry.path]
            by_path[entry.path] = FileCoverage(
                path=entry.path,
                covered=prev.covered + entry.covered,
                total=prev.total + entry.total,
            )
        else:
            by_path[entry.path] = entry

    def is_ratchet_file(rel_path: str) -> bool:
        if rel_path in ratchet_files or rel_path in ratchet_exact_files:
            return True
        return any(rel_path.startswith(prefix) for prefix in ratchet_prefixes)

    core_entries: list[FileCoverage] = []
    ratchet_entries: list[FileCoverage] = []
    for rel_path in sorted(by_path):
        entry = by_path[rel_path]
        if is_ratchet_file(rel_path):
            ratchet_entries.append(entry)
        else:
            core_entries.append(entry)

    core_covered = sum(e.covered for e in core_entries)
    core_total = sum(e.total for e in core_entries)
    core_percent = (100.0 * core_covered / core_total) if core_total else 0.0

    ratchet_covered = sum(e.covered for e in ratchet_entries)
    ratchet_total = sum(e.total for e in ratchet_entries)
    ratchet_percent = (
        (100.0 * ratchet_covered / ratchet_total) if ratchet_total else 0.0
    )

    violations: list[str] = []

    if core_total == 0:
        violations.append(f"Core tier has 0 measured {metric_label} items.")
    elif core_percent < core_min:
        violations.append(
            f"Core tier {metric_label} {core_percent:.2f}% "
            f"({core_covered}/{core_total}) is below minimum {core_min:.2f}%."
        )

    if ratchet_total == 0:
        violations.append(f"Ratchet tier has 0 measured {metric_label} items.")
    elif ratchet_percent < ratchet_tier_min:
        violations.append(
            f"Ratchet tier aggregate {metric_label} {ratchet_percent:.2f}% "
            f"({ratchet_covered}/{ratchet_total}) is below minimum "
            f"{ratchet_tier_min:.2f}%."
        )

    for expected_path, min_pct in sorted(ratchet_files.items()):
        ratchet_entry = by_path.get(expected_path)
        if ratchet_entry is None:
            violations.append(
                f"Expected ratchet file '{expected_path}' is missing from coverage report."
            )
            continue
        if ratchet_entry.percent < min_pct:
            violations.append(
                f"Ratchet file '{expected_path}' {metric_label} {ratchet_entry.percent:.2f}% "
                f"({ratchet_entry.covered}/{ratchet_entry.total}) dropped below ratchet baseline "
                f"{min_pct:.2f}%."
            )

    return GateResult(
        passed=len(violations) == 0,
        core_percent=core_percent,
        core_covered=core_covered,
        core_total=core_total,
        ratchet_percent=ratchet_percent,
        ratchet_covered=ratchet_covered,
        ratchet_total=ratchet_total,
        violations=tuple(violations),
        measured_files=tuple(by_path[k] for k in sorted(by_path)),
    )


def parse_rust_llvm_cov_summary(
    payload: dict[str, Any], project_root: Path
) -> list[FileCoverage]:
    """Extract per-file function coverage from cargo llvm-cov --json --summary-only."""
    data_list = payload.get("data")
    if not isinstance(data_list, list) or not data_list:
        raise ValueError("Invalid cargo llvm-cov JSON summary: missing 'data' entries.")

    results: list[FileCoverage] = []
    for data_block in data_list:
        for file_obj in data_block.get("files", []):
            raw_filename = file_obj.get("filename", "")
            summary = file_obj.get("summary", {})
            funcs = summary.get("functions", {})
            total = int(funcs.get("count", 0))
            covered = int(funcs.get("covered", 0))
            rel_path = normalize_rel_path(raw_filename, project_root)
            results.append(FileCoverage(path=rel_path, covered=covered, total=total))
    return results


def evaluate_rust_coverage_summary(
    payload: dict[str, Any],
    config: dict[str, Any] | None = None,
    project_root: Path | None = None,
) -> GateResult:
    """Evaluate Rust tiered function coverage from cargo llvm-cov JSON summary."""
    root = project_root or resolve_project_root()
    cfg = config or load_ratchet_config(root / "coverage_ratchet.json")
    rust_cfg = cfg["rust"]
    files = parse_rust_llvm_cov_summary(payload, root)
    ratchet_files = {k: float(v) for k, v in rust_cfg["ratchet_files"].items()}
    return _evaluate_tiers(
        files=files,
        core_min=float(rust_cfg["core_min_function_percent"]),
        ratchet_tier_min=float(rust_cfg["ratchet_tier_min_function_percent"]),
        ratchet_files=ratchet_files,
        metric_label="function coverage",
    )


def parse_python_cobertura_xml(
    xml_path: Path, project_root: Path
) -> list[FileCoverage]:
    """Extract per-file line coverage from a Cobertura coverage.xml file."""
    if not xml_path.exists():
        raise FileNotFoundError(f"Coverage XML report not found: {xml_path}")
    tree = ET.parse(xml_path)
    root_el = tree.getroot()
    results: list[FileCoverage] = []
    for cls in root_el.findall(".//class"):
        raw_filename = cls.attrib.get("filename", "")
        if not raw_filename:
            continue
        lines = cls.findall("./lines/line")
        total = len(lines)
        covered = sum(1 for line in lines if int(line.attrib.get("hits", "0")) > 0)
        rel_path = normalize_rel_path(raw_filename, project_root)
        results.append(FileCoverage(path=rel_path, covered=covered, total=total))
    return results


def evaluate_python_coverage_xml(
    xml_path: Path,
    config: dict[str, Any] | None = None,
    project_root: Path | None = None,
) -> GateResult:
    """Evaluate Python tiered line coverage from Cobertura XML."""
    root = project_root or resolve_project_root()
    cfg = config or load_ratchet_config(root / "coverage_ratchet.json")
    py_cfg = cfg["python"]
    files = parse_python_cobertura_xml(xml_path, root)
    ratchet_files = {k: float(v) for k, v in py_cfg["ratchet_files"].items()}
    ratchet_prefixes = tuple(py_cfg.get("ratchet_prefixes", ()))
    ratchet_exact = frozenset(py_cfg.get("ratchet_exact_files", ()))
    return _evaluate_tiers(
        files=files,
        core_min=float(py_cfg["core_min_line_percent"]),
        ratchet_tier_min=float(py_cfg["ratchet_tier_min_line_percent"]),
        ratchet_files=ratchet_files,
        ratchet_prefixes=ratchet_prefixes,
        ratchet_exact_files=ratchet_exact,
        metric_label="line coverage",
    )


def format_gate_report(language: str, result: GateResult) -> str:
    """Format a human-readable summary of the tiered coverage gate."""
    lines = [
        f"=== Tiered Coverage Gate ({language}) ===",
        f"  Core tier   : {result.core_percent:6.2f}% ({result.core_covered}/{result.core_total})",
        f"  Ratchet tier: {result.ratchet_percent:6.2f}% ({result.ratchet_covered}/{result.ratchet_total})",
    ]
    if result.passed:
        lines.append(f"[PASS] All {language} tiered coverage gates satisfied.")
    else:
        lines.append(f"[ERROR] {language} tiered coverage gate failed:")
        for violation in result.violations:
            lines.append(f"  - {violation}")
    return "\n".join(lines)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Enforce UALBF tiered coverage gates and ratchet baselines."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--rust-summary",
        help="Path to cargo llvm-cov JSON summary (or '-' for stdin).",
    )
    group.add_argument(
        "--python-xml",
        help="Path to Python Cobertura coverage.xml report.",
    )
    parser.add_argument(
        "--config",
        help="Optional path to coverage_ratchet.json (defaults to ualbf-project/coverage_ratchet.json).",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    project_root = resolve_project_root()
    config_path = Path(args.config) if args.config else None
    config = load_ratchet_config(config_path)

    if args.rust_summary is not None:
        if args.rust_summary == "-":
            raw_text = sys.stdin.read()
        else:
            raw_text = Path(args.rust_summary).read_text(encoding="utf-8")
        if not raw_text.strip():
            print(
                "[ERROR] Rust coverage summary input is empty.",
                file=sys.stderr,
            )
            return 1
        payload = json.loads(raw_text)
        result = evaluate_rust_coverage_summary(
            payload, config=config, project_root=project_root
        )
        language = "Rust"
    else:
        xml_path = Path(args.python_xml)
        result = evaluate_python_coverage_xml(
            xml_path, config=config, project_root=project_root
        )
        language = "Python"

    report = format_gate_report(language, result)
    stream = sys.stdout if result.passed else sys.stderr
    print(report, file=stream)
    return 0 if result.passed else 1


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
