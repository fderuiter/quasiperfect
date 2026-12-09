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
from collections.abc import Sequence
from collections.abc import Set as AbstractSet
from dataclasses import dataclass
from pathlib import Path

_PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(_PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(_PROJECT_ROOT))

import manifest_util  # noqa: E402

INFORMAL_AUTHORITY = "informal"
ALLOWLISTED_SCRATCH_PREFIXES: tuple[str, ...] = ("ualbf-project/prototypes/",)
SITE_LOCKFILE_PATH = "site/package-lock.json"
FLAKE_NIX_PATH = "flake.nix"


@dataclass(frozen=True)
class PolicyDecision:
    """Result of evaluating a pull request's changed files against the allowlist."""

    allowed: bool
    blocked_files: tuple[str, ...]
    reason: str


def resolve_repo_root() -> Path:
    """Resolve the repository root directory from this script's location."""
    return Path(__file__).resolve().parent.parent.parent


def normalize_repo_path(raw_path: str) -> str | None:
    """
    Normalize a repository-relative POSIX path, or return None if invalid.

    Delegates to ``manifest_util.normalize_repo_path`` so path traversal and
    malformed paths fail closed identically across policy and docs validation.
    """
    return manifest_util.normalize_repo_path(raw_path)


def load_docs_manifest(manifest_path: Path) -> manifest_util.DocsManifest:
    """
    Load and schema-validate ``docs_manifest.json``.

    Raises ``OSError``, ``json.JSONDecodeError``, or ``ValueError`` if the
    manifest cannot be read or has an invalid schema.
    """
    return manifest_util.load_docs_manifest(manifest_path)


def load_informal_docs(manifest_path: Path) -> frozenset[str]:
    """
    Load ``docs_manifest.json`` and return normalized exact paths marked ``informal``.

    Raises ``OSError``, ``json.JSONDecodeError``, or ``ValueError`` if the
    manifest cannot be read or has an invalid schema.
    """
    docs_manifest = load_docs_manifest(manifest_path)
    return frozenset(
        path
        for path, authority in docs_manifest.exact_entries.items()
        if authority == INFORMAL_AUTHORITY
    )


def _coerce_docs_manifest(
    docs_manifest: manifest_util.DocsManifest | AbstractSet[str],
) -> manifest_util.DocsManifest:
    if isinstance(docs_manifest, manifest_util.DocsManifest):
        return docs_manifest
    exact_entries: dict[str, str] = {}
    for raw_path in docs_manifest:
        normalized = normalize_repo_path(raw_path)
        if normalized is not None:
            exact_entries[normalized] = INFORMAL_AUTHORITY
    return manifest_util.DocsManifest(exact_entries=exact_entries, prefix_rules={})


def is_path_allowlisted(
    file_path: str,
    informal_docs: manifest_util.DocsManifest | AbstractSet[str],
    scratch_prefixes: Sequence[str] = ALLOWLISTED_SCRATCH_PREFIXES,
) -> bool:
    """Return True only if ``file_path`` explicitly matches the auto-merge allowlist."""
    normalized = normalize_repo_path(file_path)
    if normalized is None:
        return False

    docs_manifest = _coerce_docs_manifest(informal_docs)
    classification = manifest_util.classify_doc_path(normalized, docs_manifest)
    if classification == INFORMAL_AUTHORITY:
        return True
    if classification is not None:
        return False

    for prefix in scratch_prefixes:
        prefix_dir = prefix if prefix.endswith("/") else f"{prefix}/"
        if normalized.startswith(prefix_dir) and len(normalized) > len(prefix_dir):
            return True

    return False


def evaluate_pr_files(
    file_paths: Sequence[str],
    informal_docs: manifest_util.DocsManifest | AbstractSet[str],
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

    normalized_paths = {
        normalized
        for path in non_empty_paths
        if (normalized := normalize_repo_path(path)) is not None
    }
    if (
        SITE_LOCKFILE_PATH in normalized_paths
        and FLAKE_NIX_PATH not in normalized_paths
    ):
        lockfile_entries = tuple(
            path
            for path in non_empty_paths
            if normalize_repo_path(path) == SITE_LOCKFILE_PATH
        )
        other_blocked = tuple(
            path
            for path in non_empty_paths
            if path not in lockfile_entries
            and not is_path_allowlisted(path, informal_docs, scratch_prefixes)
        )
        return PolicyDecision(
            allowed=False,
            blocked_files=lockfile_entries + other_blocked,
            reason=(
                f"'{SITE_LOCKFILE_PATH}' was modified without updating "
                f"'{FLAKE_NIX_PATH}' (siteNpmDepsHash drift guardrail)."
            ),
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
    manifest_path: Path | None = None,
    scratch_prefixes: Sequence[str] = ALLOWLISTED_SCRATCH_PREFIXES,
) -> PolicyDecision:
    """Load ``docs_manifest.json`` and evaluate ``file_paths``, failing closed."""
    if manifest_path is None:
        resolved_manifest = resolve_repo_root() / "docs_manifest.json"
    else:
        resolved_manifest = manifest_path
    try:
        docs_manifest = load_docs_manifest(resolved_manifest)
    except (OSError, json.JSONDecodeError, ValueError) as exc:
        return PolicyDecision(
            allowed=False,
            blocked_files=(),
            reason=f"Failed to load docs manifest '{resolved_manifest}': {exc}",
        )

    return evaluate_pr_files(file_paths, docs_manifest, scratch_prefixes)


def main(argv: Sequence[str] | None = None) -> int:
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
