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
