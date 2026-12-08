#!/usr/bin/env python3
"""
Fail-closed allowlist policy evaluator for automated PR approval and merge.

Classifies pull request file paths using an explicit allowlist:
1. Paths registered as ``"informal"`` in ``docs_manifest.json``.
2. Paths inside explicitly allowlisted scratch directories
   (such as ``ualbf-project/prototypes/``).

Any file outside the allowlist, any empty or whitespace-only file list, any
malformed or traversal path, or any missing/invalid manifest fails closed and
blocks auto-merge.
"""

import argparse
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import AbstractSet, Optional, Sequence

INFORMAL_AUTHORITY = "informal"
ALLOWLISTED_SCRATCH_PREFIXES: tuple[str, ...] = ("ualbf-project/prototypes/",)


@dataclass(frozen=True)
class PolicyDecision:
    """Result of evaluating a pull request's changed files against the allowlist."""

    allowed: bool
    blocked_files: tuple[str, ...]
    reason: str


def resolve_repo_root() -> Path:
    """Resolve the repository root directory from this script's location."""
    return Path(__file__).resolve().parent.parent.parent


def normalize_repo_path(raw_path: str) -> Optional[str]:
    """
    Normalize a repository-relative POSIX path, or return None if invalid.

    Rejects empty paths, absolute paths, backslashes, null bytes, trailing
    slashes, and any ``.`` or ``..`` path segments so path traversal fails
    closed.
    """
    cleaned = raw_path.strip()
    if not cleaned:
        return None
    if "\\" in cleaned or "\x00" in cleaned:
        return None
    if cleaned.startswith("/"):
        return None

    while cleaned.startswith("./"):
        cleaned = cleaned[2:]

    if not cleaned or cleaned.endswith("/"):
        return None

    parts = cleaned.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return None

    return "/".join(parts)


def load_informal_docs(manifest_path: Path) -> frozenset[str]:
    """
    Load ``docs_manifest.json`` and return normalized paths marked ``informal``.

    Raises ``OSError``, ``json.JSONDecodeError``, or ``ValueError`` if the
    manifest cannot be read or has an invalid schema.
    """
    with manifest_path.open("r", encoding="utf-8") as handle:
        data = json.load(handle)

    if not isinstance(data, dict):
        raise ValueError("docs_manifest.json must contain a JSON object.")

    informal_paths: set[str] = set()
    for key, value in data.items():
        if not isinstance(key, str) or not isinstance(value, str):
            raise ValueError("docs_manifest.json entries must map strings to strings.")
        if value == INFORMAL_AUTHORITY:
            normalized = normalize_repo_path(key)
            if normalized is not None:
                informal_paths.add(normalized)

    return frozenset(informal_paths)


def is_path_allowlisted(
    file_path: str,
    informal_docs: AbstractSet[str],
    scratch_prefixes: Sequence[str] = ALLOWLISTED_SCRATCH_PREFIXES,
) -> bool:
    """Return True only if ``file_path`` explicitly matches the auto-merge allowlist."""
    normalized = normalize_repo_path(file_path)
    if normalized is None:
        return False

    if normalized in informal_docs:
        return True

    for prefix in scratch_prefixes:
        prefix_dir = prefix if prefix.endswith("/") else f"{prefix}/"
        if normalized.startswith(prefix_dir) and len(normalized) > len(prefix_dir):
            return True

    return False


def evaluate_pr_files(
    file_paths: Sequence[str],
    informal_docs: AbstractSet[str],
    scratch_prefixes: Sequence[str] = ALLOWLISTED_SCRATCH_PREFIXES,
) -> PolicyDecision:
    """
    Evaluate all changed file paths in a pull request.

    Fails closed when ``file_paths`` is empty (or whitespace-only) or when any
    single path is not explicitly allowlisted.
    """
    non_empty_paths = [path.strip() for path in file_paths if path.strip()]
    if not non_empty_paths:
        return PolicyDecision(
            allowed=False,
            blocked_files=(),
            reason="PR file list is empty; failing closed.",
        )

    blocked = tuple(
        path
        for path in non_empty_paths
        if not is_path_allowlisted(path, informal_docs, scratch_prefixes)
    )
    if blocked:
        return PolicyDecision(
            allowed=False,
            blocked_files=blocked,
            reason=f"{len(blocked)} file(s) outside auto-merge allowlist.",
        )

    return PolicyDecision(
        allowed=True,
        blocked_files=(),
        reason=f"All {len(non_empty_paths)} file(s) match auto-merge allowlist.",
    )


def evaluate_pr_files_from_manifest(
    file_paths: Sequence[str],
    manifest_path: Optional[Path] = None,
    scratch_prefixes: Sequence[str] = ALLOWLISTED_SCRATCH_PREFIXES,
) -> PolicyDecision:
    """Load ``docs_manifest.json`` and evaluate ``file_paths``, failing closed."""
    if manifest_path is None:
        resolved_manifest = resolve_repo_root() / "docs_manifest.json"
    else:
        resolved_manifest = manifest_path
    try:
        informal_docs = load_informal_docs(resolved_manifest)
    except (OSError, json.JSONDecodeError, ValueError) as exc:
        return PolicyDecision(
            allowed=False,
            blocked_files=(),
            reason=f"Failed to load docs manifest '{resolved_manifest}': {exc}",
        )

    return evaluate_pr_files(file_paths, informal_docs, scratch_prefixes)


def main(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entry point for evaluating a newline-delimited PR file list."""
    parser = argparse.ArgumentParser(
        description="Evaluate changed PR files against the fail-closed allowlist."
    )
    parser.add_argument(
        "pr_files_path",
        type=Path,
        help="Path to newline-delimited list of files modified in the PR.",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        default=None,
        help="Optional path to docs_manifest.json (defaults to repo root).",
    )
    args = parser.parse_args(argv)

    try:
        content = args.pr_files_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(
            f"ERROR: Could not read PR file list '{args.pr_files_path}': {exc}",
            file=sys.stderr,
        )
        print("AUTO_MERGE_ALLOWED=0")
        return 1

    file_paths = content.splitlines()
    decision = evaluate_pr_files_from_manifest(
        file_paths=file_paths,
        manifest_path=args.manifest,
    )

    print(decision.reason)
    for blocked in decision.blocked_files:
        print(f"Blocked file: {blocked}")

    if decision.allowed:
        print("AUTO_MERGE_ALLOWED=1")
        return 0

    print("AUTO_MERGE_ALLOWED=0")
    return 1


if __name__ == "__main__":
    sys.exit(main())
