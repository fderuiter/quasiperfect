#!/usr/bin/env python3
"""Synchronize Active Proof/Source Files Index sections in subproject READMEs."""

from __future__ import annotations

import argparse
import os
import re
import sys
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from docs_validation_lib.alignment import (  # noqa: E402
    ACTIVE_FILES_INDEX_TARGETS,
    discover_active_files,
)

HEADING_RE = re.compile(
    r"^##\s+Active\s+(?:Proof|Source)\s+Files\s+Index\b", re.IGNORECASE
)
ENTRY_RE = re.compile(r"^\s*-\s+`([^`]+)`\s*$")

# Internal shard, assembly, generated, and legacy helper modules not imported
# directly by the root `UALBF.lean` aggregator (either imported transitively by
# their parent certificate/bridge modules or built as standalone targets).
ROOT_IMPORT_EXCLUDED_FILES = frozenset(
    {
        "UALBF/FFI_generated.lean",
        "UALBF/ManifestConstants.lean",
        "UALBF/QPN/Coprime3Omega8Cert.lean",
        "UALBF/QPN/Div3Omega8Cert.lean",
        "UALBF/QPN/Div3Omega8CertAssembly.lean",
        "UALBF/QPN/HagisCohen.lean",
        "UALBF/QPN/HagisCohenCert.lean",
        "UALBF/QPN/HagisCohenCore.lean",
        "UALBF/QPN/HagisCohenVerifier.lean",
        "UALBF/QPN/Smoothness97CertAssembly.lean",
    }
)
SHARD_FILE_RE = re.compile(r"(?:Shard\d+|Cert\d+)\.lean$")


def _rel_lean_to_module(rel_path: str) -> str:
    return rel_path[: -len(".lean")].replace("/", ".")


def generate_ualbf_root_imports(lean_proofs_dir: str | Path) -> str:
    """Deterministically generate layer-grouped imports for `lean4-proofs/UALBF.lean`."""
    proof_root = Path(lean_proofs_dir)
    discovered = discover_active_files(str(proof_root), ".lean")

    layer0: list[str] = []
    layer1: list[str] = []
    layer2: list[str] = []
    layer3: list[str] = []
    ffi_core: list[str] = []
    ffi_bridges: list[str] = []
    layer4: list[str] = []

    for rel in discovered:
        if not rel.startswith("UALBF/") or not rel.endswith(".lean"):
            continue
        if rel in ROOT_IMPORT_EXCLUDED_FILES or SHARD_FILE_RE.search(rel):
            continue

        mod = _rel_lean_to_module(rel)
        if rel in ("UALBF/Attributes.lean", "UALBF/Basic.lean"):
            layer0.append(mod)
        elif rel.startswith("UALBF/Pure/"):
            layer1.append(mod)
        elif rel.startswith("UALBF/QPN/"):
            layer2.append(mod)
        elif rel.startswith("UALBF/Engine/") and rel.endswith("Bridge.lean"):
            ffi_bridges.append(mod)
        elif rel.startswith("UALBF/Engine/") or rel == "UALBF/BloomFilter.lean":
            layer3.append(mod)
        elif rel == "UALBF/FFI.lean":
            ffi_core.append(mod)
        elif rel.startswith("UALBF/Certificate/"):
            layer4.append(mod)
        else:
            layer0.append(mod)

    layer0_order = {"UALBF.Attributes": 0, "UALBF.Basic": 1}
    layer0.sort(key=lambda m: (layer0_order.get(m, 2), m))
    layer1.sort()
    layer2.sort()
    layer3.sort(key=lambda m: (1 if m == "UALBF.BloomFilter" else 0, m))
    ffi_all = sorted(ffi_core) + sorted(ffi_bridges)
    layer4.sort()

    sections: list[tuple[str, list[str]]] = [
        ("-- Layer 0: Definitions", layer0),
        ("-- Layer 1: Pure Mathematics (no QPN hypothesis)", layer1),
        ("-- Layer 2: QPN Theory (requires IsQuasiperfect)", layer2),
        ("-- Layer 3: Engine Verification", layer3),
        ("-- FFI: C-linkage exports", ffi_all),
        ("-- Layer 4: Standalone Proof-Tree Certificate Verifier", layer4),
    ]

    lines = [
        "-- UALBF: Universal Arithmetic Lower Bound Framework",
        "-- Root import file for the Lean 4 proof library",
        "",
    ]
    for header, mods in sections:
        if not mods:
            continue
        lines.append(header)
        for mod in mods:
            lines.append(f"import {mod}")
        lines.append("")

    return "\n".join(lines)


def sync_ualbf_root_imports(repo_root: str | Path, *, check: bool = False) -> bool:
    """Sync or check `ualbf-project/lean4-proofs/UALBF.lean` root imports."""
    monorepo_root = Path(repo_root).resolve()
    lean_proofs_dir = monorepo_root / "ualbf-project" / "lean4-proofs"
    ualbf_dir = lean_proofs_dir / "UALBF"
    root_lean_path = lean_proofs_dir / "UALBF.lean"
    if not ualbf_dir.is_dir():
        return True

    generated = generate_ualbf_root_imports(lean_proofs_dir)
    original = (
        root_lean_path.read_text(encoding="utf-8") if root_lean_path.is_file() else ""
    )
    if generated == original:
        return True

    rel_root = os.path.relpath(root_lean_path, monorepo_root).replace("\\", "/")
    if check:
        print(
            f"Lean root imports out of sync: {rel_root}",
            file=sys.stderr,
        )
        return False

    root_lean_path.write_text(generated, encoding="utf-8")
    print(f"Updated Lean root imports: {rel_root}")
    return True


def rewrite_active_files_index(content: str, files: list[str]) -> str:
    """Replace the bullet list inside `## Active Proof/Source Files Index` with sorted `files`."""
    lines = content.splitlines(keepends=True)
    heading_idx: int | None = None
    section_end = len(lines)

    for idx, line in enumerate(lines):
        stripped = line.strip()
        if heading_idx is None:
            if HEADING_RE.match(stripped):
                heading_idx = idx
        elif re.match(r"^##\s+", stripped):
            section_end = idx
            break

    if heading_idx is None:
        return content

    first_bullet: int | None = None
    last_bullet: int | None = None
    for idx in range(heading_idx + 1, section_end):
        if ENTRY_RE.match(lines[idx]):
            if first_bullet is None:
                first_bullet = idx
            last_bullet = idx

    new_bullets = [f"- `{path}`\n" for path in sorted(files)]
    if first_bullet is not None and last_bullet is not None:
        updated = lines[:first_bullet] + new_bullets + lines[last_bullet + 1 :]
    else:
        insert_at = section_end
        prefix = ["\n"] if insert_at > 0 and lines[insert_at - 1].strip() != "" else []
        updated = lines[:insert_at] + prefix + new_bullets + lines[insert_at:]

    return "".join(updated)


def sync_active_file_indices(repo_root: str | Path, *, check: bool = False) -> bool:
    """Sync or check Active Files Index sections across all configured subproject READMEs."""
    monorepo_root = Path(repo_root).resolve()
    all_synced = True

    for rel_dir, ext in ACTIVE_FILES_INDEX_TARGETS:
        subproject_dir = monorepo_root / rel_dir
        readme_path = subproject_dir / "README.md"
        if not readme_path.is_file():
            continue

        original = readme_path.read_text(encoding="utf-8")
        discovered = discover_active_files(str(subproject_dir), ext)
        updated = rewrite_active_files_index(original, discovered)
        if updated != original:
            rel_readme = os.path.relpath(readme_path, monorepo_root).replace("\\", "/")
            if check:
                print(
                    f"Active Files Index out of sync: {rel_readme}",
                    file=sys.stderr,
                )
                all_synced = False
            else:
                readme_path.write_text(updated, encoding="utf-8")
                print(f"Updated Active Files Index: {rel_readme}")

    if not sync_ualbf_root_imports(monorepo_root, check=check):
        all_synced = False

    return all_synced


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Synchronize Active Proof/Source Files Index sections in subproject READMEs."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Exit non-zero if any Active Files Index is out of sync without modifying files.",
    )
    parser.add_argument(
        "--repo-root",
        default=str(PROJECT_ROOT.parent),
        help="Path to the monorepo root (defaults to parent of ualbf-project).",
    )
    args = parser.parse_args(argv)
    ok = sync_active_file_indices(args.repo_root, check=args.check)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
