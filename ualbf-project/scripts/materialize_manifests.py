#!/usr/bin/env python3
"""Materialize gitignored compatibility manifests from `lake exe export-manifest` JSON.

Zero-regex build-time adapter: reads the authoritative Lean-kernel JSON emitted by
`lake exe export-manifest` (using `Lean.Environment` + `Lean.collectAxioms`) and writes
gitignored `proof_manifest.json` and `bounds_manifest.json` for downstream tools
(`site/`, `paper/`, legacy Rust/Python checks) without committing derived files.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

_PROJECT_DIR = Path(__file__).resolve().parents[1]
if str(_PROJECT_DIR) not in sys.path:
    sys.path.insert(0, str(_PROJECT_DIR))

from auditor_lib.bindings import parse_semantic_verification_report  # noqa: E402
from auditor_lib.env import GHOST_PRUNING_BINDINGS  # noqa: E402


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _build_bounds_manifest(manifest: dict[str, Any]) -> dict[str, Any]:
    bounds = manifest.get("bounds")
    if isinstance(bounds, dict) and bounds:
        return bounds
    raise ValueError("Input manifest.json is missing required 'bounds' object.")


def _build_ghost_pruning_bindings(
    theorems_out: list[dict[str, Any]],
) -> dict[str, dict[str, str]]:
    thm_by_name: dict[str, str] = {}
    for entry in theorems_out:
        name = str(entry["name"])
        csum = str(entry.get("checksum", ""))
        thm_by_name[name] = csum

    bindings: dict[str, dict[str, str]] = {}
    missing: list[str] = []
    for rust_fn, lean_thm in GHOST_PRUNING_BINDINGS.items():
        csum_opt = thm_by_name.get(lean_thm)
        if not csum_opt:
            missing.append(f"{rust_fn} -> {lean_thm}")
            continue
        bindings[rust_fn] = {
            "lean_theorem": lean_thm,
            "theorem_hash": csum_opt,
        }
    if missing:
        raise ValueError(
            "Missing required ghost pruning theorems in manifest.json: "
            + ", ".join(missing)
        )
    return bindings


def _build_proof_manifest(
    manifest: dict[str, Any], repo_root: Path, bounds_hash: str, out_dir: Path
) -> dict[str, Any]:
    raw_theorems = manifest.get("theorems", [])
    if not isinstance(raw_theorems, list):
        raise ValueError("Input manifest.json 'theorems' field must be a list.")

    file_checksums: dict[str, str] = {}
    theorems_out: list[dict[str, Any]] = []

    for entry in raw_theorems:
        if not isinstance(entry, dict):
            continue
        rel_file = str(entry["file"])
        if rel_file not in file_checksums:
            abs_file = repo_root / rel_file
            file_checksums[rel_file] = (
                _sha256_file(abs_file) if abs_file.is_file() else ""
            )
        thm_obj: dict[str, Any] = {
            "name": str(entry["name"]),
            "file": rel_file,
            "status": str(entry.get("status", "proven")),
            "checksum": file_checksums[rel_file],
        }
        if thm_obj["status"] == "conjectural":
            thm_obj["hypothesis_dependency"] = "ABCConjecture"
        theorems_out.append(thm_obj)

    for target_dir in ("NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"):
        root_dir = repo_root / target_dir
        if root_dir.is_dir():
            for lean_file in sorted(root_dir.rglob("*.lean")):
                rel = lean_file.relative_to(repo_root).as_posix()
                if rel not in file_checksums:
                    file_checksums[rel] = _sha256_file(lean_file)

    proof_files = [
        {"file": rel, "checksum": csum} for rel, csum in sorted(file_checksums.items())
    ]

    ghost_pruning_bindings = _build_ghost_pruning_bindings(theorems_out)

    proof_manifest: dict[str, Any] = {
        "schema_version": str(manifest.get("schema_version", "2.0")),
        "toolchain": str(manifest.get("toolchain", "leanprover/lean4:v4.30.0")),
        "summary": manifest.get("summary", {}),
        "theorems": theorems_out,
        "proof_files": proof_files,
        "bounds_manifest_hash": bounds_hash,
        "ghost_pruning_bindings": ghost_pruning_bindings,
        "cross_language_bindings": [],
    }

    report_path = out_dir / "semantic_verification_report.md"
    if not report_path.is_file():
        report_path = _PROJECT_DIR / "semantic_verification_report.md"
    if report_path.is_file():
        project_root = (
            out_dir if (out_dir / "rust-engine" / "src").is_dir() else _PROJECT_DIR
        )
        proof_manifest["cross_language_bindings"] = parse_semantic_verification_report(
            str(report_path),
            manifest=proof_manifest,
            repo_root=str(project_root),
        )

    return proof_manifest


def materialize(manifest_path: Path, out_dir: Path, repo_root: Path) -> None:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(manifest, dict):
        raise ValueError("manifest.json must be a JSON object.")

    out_dir.mkdir(parents=True, exist_ok=True)
    bounds_data = _build_bounds_manifest(manifest)
    bounds_path = out_dir / "bounds_manifest.json"
    bounds_text = json.dumps(bounds_data, indent=2) + "\n"
    bounds_path.write_text(bounds_text, encoding="utf-8")
    bounds_hash = hashlib.sha256(bounds_text.encode("utf-8")).hexdigest()

    proof_data = _build_proof_manifest(manifest, repo_root, bounds_hash, out_dir)
    proof_path = out_dir / "proof_manifest.json"
    proof_path.write_text(json.dumps(proof_data, indent=2) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Materialize build-time compatibility manifests from export-manifest JSON."
    )
    parser.add_argument(
        "--input",
        type=Path,
        default=Path("manifest.json"),
        help="Path to manifest.json emitted by `lake exe export-manifest`.",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("ualbf-project"),
        help="Directory where gitignored proof_manifest.json and bounds_manifest.json are written.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root containing NumberTheory/, Quasiperfect/, QuasiperfectCerts/, Search/.",
    )
    args = parser.parse_args(argv)
    materialize(args.input.resolve(), args.out_dir.resolve(), args.repo_root.resolve())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
