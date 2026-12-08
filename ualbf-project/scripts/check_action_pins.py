#!/usr/bin/env python3
"""
GitHub Actions SHA Pin Verification
===================================

Scans GitHub Actions workflow files (``.github/workflows/*.yml`` / ``*.yaml``)
and composite action definitions (``.github/actions/*/action.yml`` / ``action.yaml``)
and fails closed with a non-zero exit code when any non-local ``uses:``
reference is not pinned to a full 40-character hexadecimal commit SHA.

Local composite action references starting with ``./`` are allowed.
Uses only the Python standard library so no additional dependencies are required.
"""

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Optional, Sequence

USES_LINE_RE = re.compile(r"^\s*(?:-\s+)?uses\s*:(.*)$")
BLOCK_SCALAR_RE = re.compile(r":\s*[|>][+-]?\d*(?:\s+#.*)?$")
PINNED_ACTION_RE = re.compile(
    r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_./-]+)?@[0-9a-fA-F]{40}$"
)
LOCAL_ACTION_PREFIX = "./"


@dataclass(frozen=True)
class PinViolation:
    """Represents a single unpinned or malformed ``uses:`` reference."""

    file_path: Path
    line_number: int
    raw_reference: str
    reason: str


def resolve_repo_root() -> Path:
    """Resolve the repository root directory from this script's location."""
    return Path(__file__).resolve().parent.parent.parent


def discover_action_files(repo_root: Path) -> list[Path]:
    """Return sorted workflow and composite action YAML files under ``repo_root``."""
    discovered: set[Path] = set()
    workflows_dir = repo_root / ".github" / "workflows"
    if workflows_dir.is_dir():
        for pattern in ("*.yml", "*.yaml"):
            discovered.update(workflows_dir.glob(pattern))

    actions_dir = repo_root / ".github" / "actions"
    if actions_dir.is_dir():
        for pattern in ("*/action.yml", "*/action.yaml"):
            discovered.update(actions_dir.glob(pattern))

    return sorted(path for path in discovered if path.is_file())


def parse_uses_value(raw_value: str) -> str:
    """Extract the unquoted ``uses:`` target value, stripping any inline comment."""
    stripped = raw_value.strip()
    if not stripped:
        return ""

    quote_char = stripped[0]
    if quote_char in ("'", '"'):
        end_idx = stripped.find(quote_char, 1)
        if end_idx != -1:
            return stripped[1:end_idx].strip()
        return stripped[1:].strip()

    # Unquoted YAML scalar: an inline comment starts with '#' preceded by whitespace
    comment_match = re.search(r"\s+#", stripped)
    if comment_match is not None:
        return stripped[: comment_match.start()].strip()
    return stripped


def validate_uses_reference(reference: str) -> Optional[str]:
    """
    Validate a parsed ``uses:`` target reference.

    Returns ``None`` if valid (local ``./`` reference or pinned 40-char hex SHA),
    otherwise returns a human-readable violation reason.
    """
    if not reference:
        return "empty 'uses:' reference"

    if reference.startswith(LOCAL_ACTION_PREFIX):
        return None

    if PINNED_ACTION_RE.fullmatch(reference):
        return None

    if "@" not in reference:
        return "missing '@<40-char-sha>' commit pin"

    _, _, ref_part = reference.rpartition("@")
    if re.fullmatch(r"[0-9a-fA-F]+", ref_part) and len(ref_part) != 40:
        return (
            f"commit SHA '{ref_part}' has length {len(ref_part)}; "
            "expected a full 40-character hexadecimal SHA"
        )

    return f"ref '{ref_part}' is not a 40-character hexadecimal commit SHA"


def check_file(file_path: Path) -> list[PinViolation]:
    """Scan a single workflow or composite action YAML file for unpinned actions."""
    violations: list[PinViolation] = []
    content = file_path.read_text(encoding="utf-8")

    block_scalar_indent: Optional[int] = None

    for line_number, line in enumerate(content.splitlines(), start=1):
        stripped = line.strip()

        if block_scalar_indent is not None:
            if not stripped:
                continue
            current_indent = len(line) - len(line.lstrip(" "))
            if current_indent > block_scalar_indent:
                continue
            block_scalar_indent = None

        if not stripped or stripped.startswith("#"):
            continue

        uses_match = USES_LINE_RE.match(line)
        if uses_match is not None:
            reference = parse_uses_value(uses_match.group(1))
            reason = validate_uses_reference(reference)
            if reason is not None:
                violations.append(
                    PinViolation(
                        file_path=file_path,
                        line_number=line_number,
                        raw_reference=reference,
                        reason=reason,
                    )
                )
            continue

        if BLOCK_SCALAR_RE.search(line):
            block_scalar_indent = len(line) - len(line.lstrip(" "))

    return violations


def format_violation(violation: PinViolation, repo_root: Optional[Path] = None) -> str:
    """Format a ``PinViolation`` as a concise error line."""
    display_path = str(violation.file_path)
    if repo_root is not None:
        try:
            display_path = str(violation.file_path.relative_to(repo_root))
        except ValueError:
            pass
    ref_display = violation.raw_reference or "<empty>"
    return (
        f"ERROR: {display_path}:{violation.line_number}: "
        f"unpinned action '{ref_display}' ({violation.reason})"
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entry point for checking GitHub Actions SHA pins."""
    parser = argparse.ArgumentParser(
        description=(
            "Verify that all external GitHub Actions 'uses:' references are "
            "pinned to full 40-character hexadecimal commit SHAs."
        )
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Repository root to scan (defaults to auto-detected repo root).",
    )
    parser.add_argument(
        "files",
        nargs="*",
        type=Path,
        help="Optional explicit YAML files to check instead of auto-discovering.",
    )
    args = parser.parse_args(argv)

    repo_root = (
        args.repo_root.resolve() if args.repo_root is not None else resolve_repo_root()
    )
    target_files = (
        [path.resolve() for path in args.files]
        if args.files
        else discover_action_files(repo_root)
    )

    if not target_files:
        print(
            f"ERROR: No workflow or composite action files found under '{repo_root}'.",
            file=sys.stderr,
        )
        return 1

    all_violations: list[PinViolation] = []
    for file_path in target_files:
        try:
            all_violations.extend(check_file(file_path))
        except OSError as exc:
            print(f"ERROR: Failed to read '{file_path}': {exc}", file=sys.stderr)
            return 1

    if all_violations:
        for violation in all_violations:
            print(format_violation(violation, repo_root), file=sys.stderr)
        print(
            f"GitHub Actions pin check failed with {len(all_violations)} violation(s).",
            file=sys.stderr,
        )
        return 1

    print(f"GitHub Actions pin check passed ({len(target_files)} files checked).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
