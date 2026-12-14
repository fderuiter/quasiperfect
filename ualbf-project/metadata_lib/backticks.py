"""Backtick extraction, validation, parameter documentation matching, and code construct extraction."""

import os
import re
from typing import Any

from metadata_lib.allowlist import SAFE_COMMON_WORDS
from metadata_lib.lean_scan import extract_fqns_from_lean_content, strip_comments

SUPERSCRIPTS: dict[str, str] = {
    "⁰": "0",
    "¹": "1",
    "²": "2",
    "³": "3",
    "⁴": "4",
    "⁵": "5",
    "⁶": "6",
    "⁷": "7",
    "⁸": "8",
    "⁹": "9",
}


def get_nested_value(d: dict[str, Any], path: str) -> Any:
    """Resolve a dot-separated key path within a nested dictionary."""
    curr: Any = d
    for k in path.split("."):
        if isinstance(curr, dict) and k in curr:
            curr = curr[k]
        else:
            return None
    return curr


def find_leaf_parameters(data: Any, current_path: str = "") -> list[str]:
    """Collect dot-separated paths of leaf configuration parameters in a manifest dict."""
    paths: list[str] = []
    if isinstance(data, dict):
        for k, v in data.items():
            sub_path = f"{current_path}.{k}" if current_path else k
            if k in (
                "justification",
                "description",
                "is_axiomatic",
            ) or "citation" in sub_path.split("."):
                continue
            paths.extend(find_leaf_parameters(v, sub_path))
    elif isinstance(data, (list, int, float, bool)):
        paths.append(current_path)
    return paths


def get_parameter_candidates(path: str) -> list[str]:
    """Generate candidate documentation names for a dotted manifest parameter path."""
    parts = path.split(".")
    candidates: set[str] = set()
    candidates.add(path)
    candidates.add(path.replace(".", "_"))
    for i in range(len(parts)):
        candidates.add("_".join(parts[i:]))
    all_candidates = list(candidates)
    for c in all_candidates:
        candidates.add(c.upper())
        candidates.add(c.lower())
    return sorted(candidates)


def is_parameter_documented(doc_content: str, candidates: list[str]) -> bool:
    """Check whether any candidate parameter name appears formatted in Markdown doc_content."""
    for cand in candidates:
        if f"**{cand}**" in doc_content:
            return True
        if f"__{cand}__" in doc_content:
            return True
        if f"*{cand}*" in doc_content:
            return True
        if f"_{cand}_" in doc_content:
            return True
        if f"`{cand}`" in doc_content:
            return True

        escaped_cand = re.escape(cand)
        if re.search(
            rf"^\s*#+\s+.*?\b{escaped_cand}\b",
            doc_content,
            re.IGNORECASE | re.MULTILINE,
        ):
            return True

        bullet_pattern = rf"^\s*[-*+]\s+(?:\*\*|`|_)?{escaped_cand}(?:\*\*|`|_)?\b"
        if re.search(bullet_pattern, doc_content, re.IGNORECASE | re.MULTILINE):
            return True
    return False


def extract_backticks_with_lines(file_path: str) -> list[tuple[str, int]]:
    """Extract inline backticked spans outside fenced code blocks with 1-based line numbers."""
    items: list[tuple[str, int]] = []
    if not os.path.exists(file_path):
        return items
    in_code_block = False
    with open(file_path, encoding="utf-8") as f:
        for line_no, line in enumerate(f, 1):
            if line.strip().startswith("```"):
                in_code_block = not in_code_block
                continue
            if in_code_block:
                continue
            matches = re.findall(r"`([^`]+)`", line)
            for m in matches:
                items.append((m, line_no))
    return items


def verify_module_readme_references(
    readme_path: str,
    module_dir: str,
    extensions: tuple[str, ...],
) -> list[str]:
    """
    Verify that every source file path referenced in backticks in a module README
    exists on disk, without requiring an exhaustive manual file list.
    """
    if not os.path.exists(readme_path):
        return []

    exclude_dirs = {".lake", "build", "target", ".git"}
    existing_basenames: set[str] = set()
    for _root, dirs, files in os.walk(module_dir):
        is_rust_engine = os.path.basename(_root) == "rust-engine"
        dirs[:] = [
            d
            for d in dirs
            if d not in exclude_dirs or (is_rust_engine and d == "build")
        ]
        for filename in files:
            if filename.endswith(extensions):
                existing_basenames.add(filename)

    broken_errors: list[str] = []
    rel_readme = os.path.relpath(readme_path, os.path.dirname(module_dir)).replace(
        "\\", "/"
    )

    for raw_item, line_no in extract_backticks_with_lines(readme_path):
        cleaned = raw_item.strip().strip("'\"()[]")
        if not cleaned or " " in cleaned or "://" in cleaned:
            continue
        if not cleaned.endswith(extensions):
            continue

        if "/" in cleaned:
            candidates = [
                os.path.normpath(os.path.join(module_dir, cleaned)),
                os.path.normpath(os.path.join(os.path.dirname(module_dir), cleaned)),
                os.path.normpath(
                    os.path.join(os.path.dirname(os.path.dirname(module_dir)), cleaned)
                ),
            ]
            if not any(os.path.exists(c) for c in candidates):
                broken_errors.append(
                    f"Error in {rel_readme}:{line_no}: Referenced source file '{cleaned}' does not exist."
                )
        else:
            if cleaned not in existing_basenames and not os.path.exists(
                os.path.join(module_dir, cleaned)
            ):
                broken_errors.append(
                    f"Error in {rel_readme}:{line_no}: Referenced source file '{cleaned}' does not exist."
                )

    return broken_errors


_ROOT_LEAN_PACKAGES: tuple[str, ...] = (
    "NumberTheory",
    "Quasiperfect",
    "QuasiperfectCerts",
    "Search",
)


def extract_code_constructs(base_dir: str) -> set[str]:
    """Scan Lean and Rust source directories under base_dir (and root Lake packages) for declared identifiers."""
    constructs: set[str] = set()
    lean_dirs: list[str] = [os.path.join(base_dir, "lean4-proofs")]
    repo_root = os.path.dirname(os.path.abspath(base_dir))
    for pkg in _ROOT_LEAN_PACKAGES:
        pkg_dir = os.path.join(repo_root, pkg)
        if os.path.isdir(pkg_dir):
            lean_dirs.append(pkg_dir)

    for lean_dir in lean_dirs:
        if not os.path.isdir(lean_dir):
            continue
        for root, _dirs, files in os.walk(lean_dir):
            if ".lake" in root or "build" in root:
                continue
            for file in files:
                if file.endswith(".lean"):
                    path = os.path.join(root, file)
                    try:
                        with open(path, encoding="utf-8") as f:
                            content = f.read()
                        stripped = strip_comments(content, file)
                        fqns = extract_fqns_from_lean_content(stripped)
                        for fqn in fqns:
                            constructs.add(fqn)
                            constructs.add(fqn.split(".")[-1])
                    except Exception:
                        pass

    rust_dir = os.path.join(base_dir, "rust-engine")
    for root, _dirs, files in os.walk(rust_dir):
        if "target" in root:
            continue
        for file in files:
            if file.endswith(".rs"):
                path = os.path.join(root, file)
                try:
                    with open(path, encoding="utf-8") as f:
                        content = f.read()
                    stripped = strip_comments(content, file)
                    for m in re.finditer(
                        r"\b(fn|struct|enum|trait|union|const|static|type|mod)\s+([a-zA-Z0-9_]+)",
                        stripped,
                    ):
                        name = m.group(2)
                        constructs.add(name)
                except Exception:
                    pass
    return constructs


def is_backtick_valid(
    item: str,
    repo_paths: set[str],
    code_constructs: set[str],
    valid_params: set[str],
) -> bool:
    """Validate an inline backticked documentation item against allowlists, paths, constructs, and params."""
    item = item.strip()
    if not item:
        return True

    item = item.rstrip("/").strip("@#[]()'\"`")
    if not item:
        return True

    item_lower = item.lower()
    if item_lower in SAFE_COMMON_WORDS:
        return True
    if item in code_constructs or item_lower in code_constructs:
        return True
    if item in repo_paths or item_lower in repo_paths:
        return True
    if item in valid_params or item_lower in valid_params:
        return True

    if "/" in item and (
        item in repo_paths
        or os.path.exists(item)
        or os.path.exists(os.path.join("/app", item))
    ):
        return True

    tokens = re.split(r"[^a-zA-Z0-9_\-\./\+=^<>&*#]+", item)
    all_tokens_valid = True
    for tok in tokens:
        tok = tok.strip(".,;:_*-()[]{}'\"@#")
        if not tok:
            continue
        tok_lower = tok.lower()
        if re.match(r"^[0-9]+$", tok_lower) or tok_lower in {
            "",
            "<",
            ">",
            "=",
            "<=",
            ">=",
            "+",
            "-",
            "*",
            "/",
            "==",
            "&&",
            "||",
            "::",
            "mod",
            "n",
            "z",
            "p",
            "e",
            "q",
            "l",
            "r",
            "n_l",
            "s_l",
            "n_r",
            "z^2",
            "10^35",
            "10^37",
            "10^43",
            "10^45",
        }:
            continue
        if tok_lower in SAFE_COMMON_WORDS:
            continue
        if tok in code_constructs or tok_lower in code_constructs:
            continue
        if tok in repo_paths or tok_lower in repo_paths:
            continue
        if tok in valid_params or tok_lower in valid_params:
            continue
        if os.path.basename(tok) in repo_paths or tok in repo_paths:
            continue
        all_tokens_valid = False
        break

    return bool(all_tokens_valid)
