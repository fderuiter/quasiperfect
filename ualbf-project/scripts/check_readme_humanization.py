#!/usr/bin/env python3
"""
README, Repository Health Docs, and SVG Humanization Linter
===========================================================

Fails closed when audited Markdown or SVG files contain:
- Em dashes (U+2014, &mdash;, &#8212;, &#x2014;)
- En dashes (U+2013, &ndash;, &#8211;, &#x2013;)
- Prose double hyphens (" -- ") outside code blocks, inline code, comments, and tables
- Banned AI buzzwords and formulaic slop phrases
- Deprecated GitHub theme image hash fragments (#gh-dark-mode-only / #gh-light-mode-only)

Uses only the Python standard library.
"""

from __future__ import annotations

import argparse
import contextlib
import re
import sys
import xml.etree.ElementTree as ET
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

DEFAULT_MARKDOWN_FILES: tuple[str, ...] = (
    "README.md",
    "CONTRIBUTING.md",
    "SECURITY.md",
)

EM_DASH_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("em-dash-unicode", re.compile("\u2014")),
    ("em-dash-entity", re.compile(r"&mdash;|&#8212;|&#x2014;", re.IGNORECASE)),
    ("en-dash-unicode", re.compile("\u2013")),
    ("en-dash-entity", re.compile(r"&ndash;|&#8211;|&#x2013;", re.IGNORECASE)),
)

# Prose double hyphen: surrounded by whitespace (or start/end of prose phrase),
# never matching CLI flags like `--check-specs`, HTML comments `<!--`, or table rules `---`.
PROSE_DOUBLE_HYPHEN_RE = re.compile(r"(?<!-)--(?!-)")
CLI_FLAG_RE = re.compile(r"(?:^|[\s(\[`'\"*])--[A-Za-z][A-Za-z0-9-]*")

DEPRECATED_GH_THEME_FRAGMENT_RE = re.compile(
    r"#gh-(?:dark|light)-mode-only\b", re.IGNORECASE
)

BANNED_AI_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ai-buzzword-delve", re.compile(r"\bdelv(?:e|es|ed|ing)\b", re.IGNORECASE)),
    ("ai-buzzword-tapestry", re.compile(r"\btapestry\b", re.IGNORECASE)),
    ("ai-buzzword-seamless", re.compile(r"\bseamless(?:ly)?\b", re.IGNORECASE)),
    ("ai-buzzword-leverage", re.compile(r"\bleverag(?:e|es|ed|ing)\b", re.IGNORECASE)),
    ("ai-buzzword-robust", re.compile(r"\brobust(?:ly|ness)?\b", re.IGNORECASE)),
    ("ai-buzzword-cutting-edge", re.compile(r"\bcutting[- ]edge\b", re.IGNORECASE)),
    (
        "ai-buzzword-game-changer",
        re.compile(r"\bgame[- ]chang(?:er|ing)\b", re.IGNORECASE),
    ),
    (
        "ai-buzzword-revolutionize",
        re.compile(r"\brevolutioniz(?:e|es|ed|ing)\b|\brevolutionary\b", re.IGNORECASE),
    ),
    ("ai-buzzword-empower", re.compile(r"\bempower(?:s|ed|ing)?\b", re.IGNORECASE)),
    ("ai-buzzword-unlock", re.compile(r"\bunlock(?:s|ed|ing)?\b", re.IGNORECASE)),
    ("ai-buzzword-elevate", re.compile(r"\belevat(?:e|es|ed|ing)\b", re.IGNORECASE)),
    (
        "ai-buzzword-streamline",
        re.compile(r"\bstreamlin(?:e|es|ed|ing)\b", re.IGNORECASE),
    ),
    ("ai-buzzword-harness", re.compile(r"\bharness(?:es|ed|ing)?\b", re.IGNORECASE)),
    ("ai-buzzword-foster", re.compile(r"\bfoster(?:s|ed|ing)?\b", re.IGNORECASE)),
    ("ai-buzzword-holistic", re.compile(r"\bholistic(?:ally)?\b", re.IGNORECASE)),
    ("ai-buzzword-synergy", re.compile(r"\bsynerg(?:y|ies|istic)\b", re.IGNORECASE)),
    ("ai-buzzword-paradigm", re.compile(r"\bparadigm\b", re.IGNORECASE)),
    (
        "ai-buzzword-supercharge",
        re.compile(r"\bsupercharg(?:e|es|ed|ing)\b", re.IGNORECASE),
    ),
    ("ai-buzzword-effortless", re.compile(r"\beffortless(?:ly)?\b", re.IGNORECASE)),
    (
        "ai-cliche-not-just",
        re.compile(r"\bnot\s+just\b[^.\n]{1,80}\bit(?:'s|\s+is)\b", re.IGNORECASE),
    ),
    (
        "ai-cliche-whether-youre",
        re.compile(r"\bwhether\s+you(?:'re|\s+are)\b", re.IGNORECASE),
    ),
)

INLINE_CODE_RE = re.compile(r"`[^`]*`")
HTML_CODE_RE = re.compile(r"<code\b[^>]*>.*?</code>", re.IGNORECASE)
HTML_COMMENT_RE = re.compile(r"<!--.*?-->")
MARKDOWN_URL_RE = re.compile(r"\]\([^)]+\)")
HTML_ATTR_URL_RE = re.compile(r'(?:href|src|srcset)\s*=\s*"[^"]*"', re.IGNORECASE)
TABLE_DIVIDER_RE = re.compile(r"^\s*\|?(?:\s*:?-{2,}:?\s*\|)+\s*:?-{2,}:?\s*\|?\s*$")


@dataclass(frozen=True)
class LintViolation:
    """Represents a single humanization or formatting lint violation."""

    file_path: Path
    line_number: int
    rule_id: str
    excerpt: str


def resolve_repo_root() -> Path:
    """Resolve the repository root directory from this script's location."""
    return Path(__file__).resolve().parent.parent.parent


def discover_default_targets(repo_root: Path) -> list[Path]:
    """Discover default Markdown files and docs/assets/*.svg targets under repo_root."""
    targets: list[Path] = []
    for rel_name in DEFAULT_MARKDOWN_FILES:
        candidate = repo_root / rel_name
        if candidate.is_file():
            targets.append(candidate)

    assets_dir = repo_root / "docs" / "assets"
    if assets_dir.is_dir():
        targets.extend(sorted(assets_dir.glob("*.svg")))

    return targets


def _strip_markdown_non_prose(line: str) -> str:
    """Remove HTML comments, inline code spans, and link URLs for prose checks."""
    cleaned = HTML_COMMENT_RE.sub(" ", line)
    cleaned = HTML_CODE_RE.sub(" ", cleaned)
    cleaned = INLINE_CODE_RE.sub(" ", cleaned)
    cleaned = MARKDOWN_URL_RE.sub("]()", cleaned)
    cleaned = HTML_ATTR_URL_RE.sub(" ", cleaned)
    return cleaned


def _has_prose_double_hyphen(prose_line: str) -> bool:
    """Return True if a prose line contains `--` outside CLI flags and horizontal rules."""
    stripped = prose_line.strip()
    if not stripped or stripped == "---" or TABLE_DIVIDER_RE.match(stripped):
        return False
    without_flags = CLI_FLAG_RE.sub(" ", prose_line)
    return PROSE_DOUBLE_HYPHEN_RE.search(without_flags) is not None


def check_markdown_content(file_path: Path, content: str) -> list[LintViolation]:
    """Scan Markdown content for em/en dashes, prose `--`, banned AI terms, and deprecated hashes."""
    violations: list[LintViolation] = []
    in_code_block = False

    for line_number, raw_line in enumerate(content.splitlines(), start=1):
        stripped = raw_line.strip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_code_block = not in_code_block
            continue
        if in_code_block:
            continue

        if DEPRECATED_GH_THEME_FRAGMENT_RE.search(raw_line):
            violations.append(
                LintViolation(
                    file_path=file_path,
                    line_number=line_number,
                    rule_id="deprecated-gh-theme-fragment",
                    excerpt=stripped[:120],
                )
            )

        line_no_comments = HTML_COMMENT_RE.sub(" ", raw_line)
        for rule_id, pattern in EM_DASH_PATTERNS:
            if pattern.search(line_no_comments):
                violations.append(
                    LintViolation(
                        file_path=file_path,
                        line_number=line_number,
                        rule_id=rule_id,
                        excerpt=stripped[:120],
                    )
                )

        prose_line = _strip_markdown_non_prose(raw_line)
        if _has_prose_double_hyphen(prose_line):
            violations.append(
                LintViolation(
                    file_path=file_path,
                    line_number=line_number,
                    rule_id="prose-double-hyphen",
                    excerpt=stripped[:120],
                )
            )

        for rule_id, pattern in BANNED_AI_PATTERNS:
            if pattern.search(prose_line):
                violations.append(
                    LintViolation(
                        file_path=file_path,
                        line_number=line_number,
                        rule_id=rule_id,
                        excerpt=stripped[:120],
                    )
                )

    return violations


def check_svg_content(file_path: Path, content: str) -> list[LintViolation]:
    """Scan SVG content (raw text + XML text nodes) for dashes and banned AI terms."""
    violations: list[LintViolation] = []

    for line_number, raw_line in enumerate(content.splitlines(), start=1):
        stripped = raw_line.strip()
        line_no_comments = HTML_COMMENT_RE.sub(" ", raw_line)
        for rule_id, pattern in EM_DASH_PATTERNS:
            if pattern.search(line_no_comments):
                violations.append(
                    LintViolation(
                        file_path=file_path,
                        line_number=line_number,
                        rule_id=rule_id,
                        excerpt=stripped[:120],
                    )
                )

    try:
        root = ET.fromstring(content)
    except ET.ParseError as exc:
        violations.append(
            LintViolation(
                file_path=file_path,
                line_number=1,
                rule_id="invalid-svg-xml",
                excerpt=str(exc)[:120],
            )
        )
        return violations

    text_chunks: list[str] = []
    for elem in root.iter():
        tag_local = elem.tag.rsplit("}", 1)[-1].lower()
        if tag_local == "style":
            continue
        if elem.text and elem.text.strip():
            text_chunks.append(elem.text.strip())
        if elem.tail and elem.tail.strip():
            text_chunks.append(elem.tail.strip())
        for attr in ("aria-label", "title"):
            val = elem.attrib.get(attr)
            if val and val.strip():
                text_chunks.append(val.strip())

    for chunk in text_chunks:
        if _has_prose_double_hyphen(chunk):
            violations.append(
                LintViolation(
                    file_path=file_path,
                    line_number=1,
                    rule_id="prose-double-hyphen",
                    excerpt=chunk[:120],
                )
            )
        for rule_id, pattern in BANNED_AI_PATTERNS:
            if pattern.search(chunk):
                violations.append(
                    LintViolation(
                        file_path=file_path,
                        line_number=1,
                        rule_id=rule_id,
                        excerpt=chunk[:120],
                    )
                )

    return violations


def check_file(file_path: Path) -> list[LintViolation]:
    """Dispatch a file to the Markdown or SVG checker based on its extension."""
    content = file_path.read_text(encoding="utf-8")
    if file_path.suffix.lower() == ".svg":
        return check_svg_content(file_path, content)
    return check_markdown_content(file_path, content)


def format_violation(violation: LintViolation, repo_root: Path | None = None) -> str:
    """Format a LintViolation as a concise diagnostic line."""
    display_path = str(violation.file_path)
    if repo_root is not None:
        with contextlib.suppress(ValueError):
            display_path = str(violation.file_path.relative_to(repo_root))
    return (
        f"ERROR: {display_path}:{violation.line_number}: "
        f"[{violation.rule_id}] {violation.excerpt}"
    )


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entry point for README, root docs, and SVG humanization checks."""
    parser = argparse.ArgumentParser(
        description=(
            "Check README.md, CONTRIBUTING.md, SECURITY.md, and docs/assets/*.svg "
            "for em/en dashes, prose double hyphens, banned AI vocabulary, and "
            "deprecated GitHub theme image hash fragments."
        )
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Repository root directory (defaults to auto-detected repo root).",
    )
    parser.add_argument(
        "files",
        nargs="*",
        type=Path,
        help="Optional explicit files to check instead of default targets.",
    )
    args = parser.parse_args(argv)

    repo_root = (
        args.repo_root.resolve() if args.repo_root is not None else resolve_repo_root()
    )
    targets = (
        [path.resolve() for path in args.files]
        if args.files
        else discover_default_targets(repo_root)
    )

    if not targets:
        print(
            f"ERROR: No target files found under '{repo_root}'.",
            file=sys.stderr,
        )
        return 1

    all_violations: list[LintViolation] = []
    for target in targets:
        try:
            all_violations.extend(check_file(target))
        except OSError as exc:
            print(f"ERROR: Failed to read '{target}': {exc}", file=sys.stderr)
            return 1

    if all_violations:
        for violation in all_violations:
            print(format_violation(violation, repo_root), file=sys.stderr)
        print(
            f"README humanization check failed with {len(all_violations)} violation(s).",
            file=sys.stderr,
        )
        return 1

    print(f"README humanization check passed ({len(targets)} files checked).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
