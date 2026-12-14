"""
UALBF Lean Proof Discovery & Parsing Utility Module
====================================================

Standard-library-only helpers for walking Lean 4 proof source trees,
tracking Lean namespace/section/mutual scopes, scanning `.lake` build
artifact mtimes, and resolving theorem declarations to source files.
"""

import os
import re
from collections.abc import Callable, Iterator, Sequence
from pathlib import Path

EXCLUDED_LEAN_FILES: frozenset[str] = frozenset(
    {"lakefile.lean", "find_axioms.lean", "Validator.lean"}
)

EXCLUDED_LEAN_DIRS: frozenset[str] = frozenset({".lake", "Validator"})

LAKE_ARTIFACT_EXTENSIONS: tuple[str, ...] = (
    ".olean",
    ".trace",
    ".hash",
    ".o",
    ".ot",
    ".a",
    ".so",
    ".ilean",
    ".dylib",
    ".dll",
    ".c",
)

BUILTIN_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)


def _strip_lean_comments(content: str) -> str:
    """Strip Lean line (`--`) and nested block (`/- ... -/`) comments while preserving string literals."""
    out: list[str] = []
    i = 0
    n = len(content)
    block_depth = 0
    in_string = False

    while i < n:
        ch = content[i]
        nxt = content[i + 1] if i + 1 < n else ""

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and content[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1

    return "".join(out)


ROOT_LAKE_PROOF_DIRS: tuple[str, ...] = (
    "NumberTheory",
    "Quasiperfect",
    "QuasiperfectCerts",
    "Search",
)


def iter_lean_proof_files(proof_dir: str | Path) -> Iterator[tuple[str, str]]:
    """
    Walk `.lean` proof source files under `proof_dir`, skipping `.lake`,
    the top-level `Validator/` tooling directory, and excluded infrastructure
    files (`lakefile.lean`, `find_axioms.lean`, `Validator.lean`).

    When `proof_dir` is a root Lake workspace containing `lakefile.toml`, walks
    only the canonical proof library directories (`NumberTheory`, `Quasiperfect`,
    `QuasiperfectCerts`, `Search`).

    Yields `(full_path, rel_path)` pairs in deterministic sorted order.
    """
    proof_dir_str = os.fspath(proof_dir)
    if not os.path.exists(proof_dir_str):
        return

    walk_roots: list[str]
    if os.path.isfile(os.path.join(proof_dir_str, "lakefile.toml")):
        walk_roots = [
            os.path.join(proof_dir_str, d)
            for d in ROOT_LAKE_PROOF_DIRS
            if os.path.isdir(os.path.join(proof_dir_str, d))
        ]
    else:
        walk_roots = [proof_dir_str]

    collected: list[tuple[str, str]] = []
    for walk_root in walk_roots:
        for root, dirs, files in os.walk(walk_root):
            is_top_level = os.path.abspath(root) == os.path.abspath(proof_dir_str)
            dirs[:] = sorted(
                d
                for d in dirs
                if d != ".lake" and not (is_top_level and d in EXCLUDED_LEAN_DIRS)
            )
            if ".lake" in root:
                continue
            for file in sorted(files):
                if file.endswith(".lean") and file not in EXCLUDED_LEAN_FILES:
                    full_path = os.path.join(root, file)
                    rel_path = os.path.relpath(full_path, proof_dir_str).replace(
                        os.sep, "/"
                    )
                    collected.append((full_path, rel_path))

    collected.sort(key=lambda item: item[1])
    yield from collected


def scan_lean_scopes(
    stripped_content: str,
    keywords: str,
    track_mutual: bool = False,
) -> list[tuple[str, str, str]]:
    """
    Erase string literals from comment-stripped Lean source, scan for
    declaration and scope keywords, maintain a `namespace`/`section`/`end`
    (and optionally `mutual`) scope stack, and return `(keyword, name, fqn)`
    tuples for all matched declarations.
    """
    stripped_no_strings = re.sub(r'"([^"\\]|\\.)*"', '""', stripped_content)

    results: list[tuple[str, str, str]] = []
    scope_stack: list[tuple[str, str | None]] = []

    pattern = re.compile(
        rf"\b({keywords})\b(?:\s+(?!(?:{keywords})\b)([a-zA-Z0-9_'\.]+))?"
    )

    for m in re.finditer(pattern, stripped_no_strings):
        keyword = m.group(1)
        name = m.group(2)

        if keyword == "namespace":
            if name:
                scope_stack.append(("namespace", name))
        elif keyword == "section":
            scope_stack.append(("section", name if name else None))
        elif track_mutual and keyword == "mutual":
            scope_stack.append(("mutual", name if name else None))
        elif keyword == "end":
            if name:
                match_idx = None
                for idx in range(len(scope_stack) - 1, -1, -1):
                    if scope_stack[idx][1] == name:
                        match_idx = idx
                        break
                if match_idx is not None:
                    scope_stack = scope_stack[:match_idx]
                elif scope_stack:
                    scope_stack.pop()
            else:
                if scope_stack:
                    scope_stack.pop()
        else:
            if name:
                active_namespaces = [
                    frame[1]
                    for frame in scope_stack
                    if frame[0] == "namespace" and frame[1]
                ]
                full_prefix = ".".join(active_namespaces)
                fqn = f"{full_prefix}.{name}" if full_prefix else name
                results.append((keyword, name, fqn))

    return results


def get_lake_artifact_past_mtime(
    cwd: str | Path,
    walk_fn: Callable[[str], Iterator[tuple[str, list[str], list[str]]]] | None = None,
) -> float:
    """
    Scan `<cwd>/.lake` for Lake/Lean build artifacts across all 11 artifact
    extensions and return `max(0.0, min_mtime - 3600.0)` (or `0.0` if none
    are found).
    """
    min_mtime: float | None = None
    lake_dir = os.path.join(os.fspath(cwd), ".lake")
    walker = walk_fn if walk_fn is not None else os.walk

    if os.path.exists(lake_dir):
        for root, _, files in walker(lake_dir):
            for f in files:
                if f.endswith(LAKE_ARTIFACT_EXTENSIONS):
                    try:
                        st = os.stat(os.path.join(root, f))
                        if min_mtime is None or st.st_mtime < min_mtime:
                            min_mtime = st.st_mtime
                    except Exception:
                        pass

    if min_mtime is None:
        return 0.0
    return max(0.0, min_mtime - 3600.0)


def resolve_theorem_file(
    thm: str,
    cwd: str | Path,
    proof_dir: str | Path,
    disk_proof_files: Sequence[str],
    default_file: str,
) -> str:
    """
    Resolve a fully qualified Lean declaration name `thm` to its relative
    `.lean` file path by probing module-prefix paths under `cwd` first, then
    falling back to scanning `disk_proof_files` under `proof_dir`/`cwd`, and
    finally returning `default_file`.
    """
    cwd_str = os.fspath(cwd)
    proof_dir_str = os.fspath(proof_dir)
    parts = thm.split(".")
    short_name = parts[-1]
    decl_pattern = re.compile(
        r"\b(theorem|def|class|structure|lemma)\s+(?:[a-zA-Z0-9_]+\.)*"
        + re.escape(short_name)
        + r"\b"
    )

    found_file: str | None = None
    for i in range(len(parts) - 1, 0, -1):
        possible_rel = "/".join(parts[:i]) + ".lean"
        possible_path = os.path.join(cwd_str, possible_rel)
        if os.path.exists(possible_path):
            try:
                with open(possible_path, encoding="utf-8") as f:
                    content = f.read()
                if decl_pattern.search(content):
                    found_file = possible_rel
                    break
            except Exception:
                pass

    if not found_file or found_file == "UALBF.lean":
        candidates: list[tuple[str, str]] = []
        for pf in sorted(disk_proof_files):
            pf_in_proof_dir = os.path.join(proof_dir_str, pf)
            pf_path = (
                pf_in_proof_dir
                if os.path.exists(pf_in_proof_dir)
                else os.path.join(cwd_str, pf)
            )
            if os.path.exists(pf_path):
                try:
                    with open(pf_path, encoding="utf-8") as f:
                        content = f.read()
                    if decl_pattern.search(content):
                        candidates.append((pf, content))
                except Exception:
                    pass

        if len(candidates) == 1:
            found_file = candidates[0][0]
        elif len(candidates) > 1:
            scope_keywords = (
                "theorem|def|class|structure|lemma|namespace|section|mutual|end"
            )
            for pf, content in candidates:
                stripped = _strip_lean_comments(content)
                scopes = scan_lean_scopes(stripped, scope_keywords, track_mutual=True)
                if any(fqn == thm for _, _, fqn in scopes):
                    found_file = pf
                    break
            if not found_file or found_file == "UALBF.lean":
                found_file = candidates[0][0]

    return found_file if found_file else default_file
