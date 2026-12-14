"""Lean and Rust comment stripping, FQN extraction, axiom scanning, and axiomatic bounds validation."""

import os
import re
from typing import Any

import lean_util


def strip_comments(text: str, filename: str) -> str:
    """Strip single-line and nested block comments from Rust (.rs) or Lean (.lean) source."""
    _, ext = os.path.splitext(filename)
    is_rust = ext == ".rs"
    is_lean = ext == ".lean"

    if not is_rust and not is_lean:
        return text

    result: list[str] = []
    i = 0
    n = len(text)

    block_depth = 0
    in_string = False
    in_char = False
    in_line_comment = False

    while i < n:
        if in_line_comment:
            if text[i] == "\n":
                in_line_comment = False
                result.append("\n")
            i += 1
        elif block_depth > 0:
            if is_rust and text[i : i + 2] == "*/":
                block_depth -= 1
                i += 2
            elif is_rust and text[i : i + 2] == "/*":
                block_depth += 1
                i += 2
            elif is_lean and text[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            elif is_lean and text[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            else:
                if text[i] == "\n":
                    result.append("\n")
                i += 1
        elif in_string:
            if text[i] == "\\":
                result.append(text[i])
                if i + 1 < n:
                    result.append(text[i + 1])
                i += 2
            elif text[i] == '"':
                in_string = False
                result.append('"')
                i += 1
            else:
                result.append(text[i])
                i += 1
        elif in_char:
            if text[i] == "\\":
                result.append(text[i])
                if i + 1 < n:
                    result.append(text[i + 1])
                i += 2
            elif text[i] == "'":
                in_char = False
                result.append("'")
                i += 1
            else:
                result.append(text[i])
                i += 1
        else:
            if (
                is_rust
                and text[i : i + 2] == "//"
                or is_lean
                and text[i : i + 2] == "--"
            ):
                in_line_comment = True
                i += 2
            elif (
                is_rust
                and text[i : i + 2] == "/*"
                or is_lean
                and text[i : i + 2] == "/-"
            ):
                block_depth = 1
                i += 2
            elif text[i] == '"':
                in_string = True
                result.append('"')
                i += 1
            elif is_rust and text[i] == "'":
                in_char = True
                result.append("'")
                i += 1
            else:
                result.append(text[i])
                i += 1

    return "".join(result)


def extract_fqns_from_lean_content(stripped: str) -> list[str]:
    """Extract fully-qualified Lean declaration names from comment-stripped Lean content."""
    keywords = (
        "namespace|section|end|def|theorem|lemma|structure|inductive|class|"
        "instance|abbrev|axiom|opaque|macro|syntax|elab|notation|mutual"
    )
    return [
        fqn
        for _, _, fqn in lean_util.scan_lean_scopes(
            stripped, keywords, track_mutual=True
        )
    ]


def extract_axioms_from_lean_source(cwd: str) -> list[dict[str, str]]:
    """
    Scans all .lean source files under cwd for raw axiom declarations,
    stripping comments first and keeping track of namespaces and sections.
    Returns a list of dicts: [{"name": fqn, "file": rel_path}]
    """
    discovered_axioms: list[dict[str, str]] = []
    if not os.path.exists(cwd):
        return discovered_axioms

    keywords = "namespace|section|end|axiom"
    for full_path, rel_path in lean_util.iter_lean_proof_files(cwd):
        try:
            with open(full_path, encoding="utf-8") as f:
                content = f.read()
        except Exception:
            continue

        stripped = strip_comments(content, os.path.basename(full_path))
        for keyword, name, fqn in lean_util.scan_lean_scopes(
            stripped, keywords, track_mutual=False
        ):
            if keyword == "axiom" and name not in lean_util.BUILTIN_LEAN_AXIOMS:
                discovered_axioms.append({"name": fqn, "file": rel_path})

    return discovered_axioms


def validate_axiomatic_bounds_manifest(
    base_dir: str, bounds_data: dict[str, Any]
) -> int:
    """
    Cross-references Lean AST discovered axioms with bounds_manifest.json.
    Any bound backed by a discovered Lean axiom must have 'is_axiomatic': true.
    """
    errors = 0
    lean_dirs: list[str] = [os.path.join(base_dir, "lean4-proofs")]
    repo_root = os.path.dirname(os.path.abspath(base_dir))
    for pkg in ("NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"):
        pkg_dir = os.path.join(repo_root, pkg)
        if os.path.isdir(pkg_dir):
            lean_dirs.append(pkg_dir)
    discovered_axioms = []
    for lean_dir in lean_dirs:
        discovered_axioms.extend(extract_axioms_from_lean_source(lean_dir))

    known_mappings = {
        "div_5_coprime_3": ["div_5_coprime_3"],
        "prasad_sunitha": ["coprime_15"],
        "hagis1982": ["hagis1982"],
    }

    bound_entries: dict[str, dict[str, Any]] = {}

    def collect_bounds(data: Any, path: str = "") -> None:
        if isinstance(data, dict):
            if "is_axiomatic" in data:
                bound_entries[path] = data
            for k, v in data.items():
                sub_path = f"{path}.{k}" if path else k
                collect_bounds(v, sub_path)

    collect_bounds(bounds_data)

    for ax in discovered_axioms:
        ax_fqn = ax["name"]
        ax_short = ax_fqn.split(".")[-1]

        matched_bound_path: str | None = None
        for bound_path in bound_entries:
            bound_key = bound_path.split(".")[-1]
            if bound_key in ax_fqn or ax_short.startswith(f"qpn_{bound_key}"):
                matched_bound_path = bound_path
                break
            if bound_key in known_mappings:
                for alias in known_mappings[bound_key]:
                    if alias in ax_fqn:
                        matched_bound_path = bound_path
                        break

        if matched_bound_path:
            bound_dict = bound_entries[matched_bound_path]
            if not bound_dict.get("is_axiomatic", False):
                print(
                    f"Error: Discovered Lean AST axiom '{ax_fqn}' in '{ax['file']}' for bound '{matched_bound_path}', but 'is_axiomatic' is set to false in bounds_manifest.json."
                )
                errors += 1
        else:
            print(
                f"Error: Discovered Lean AST axiom '{ax_fqn}' in '{ax['file']}' has no corresponding entry in bounds_manifest.json."
            )
            errors += 1

    return errors


def find_construct(content_stripped: str, construct: str, filename: str) -> bool:
    """Check whether a code construct exists in comment-stripped source content."""
    _, ext = os.path.splitext(filename)

    if ext == ".lean":
        fqns = extract_fqns_from_lean_content(content_stripped)
        if "." in construct:
            return construct in fqns
        return any(fqn == construct or fqn.split(".")[-1] == construct for fqn in fqns)

    names_to_try = [construct]
    if "." in construct:
        names_to_try.append(construct.split(".")[-1])

    for name in names_to_try:
        if ext == ".rs":
            keywords = r"(fn|struct|enum|trait|union|const|static|type|mod)"
            pattern = rf"\b{keywords}\s+{re.escape(name)}\b"
        else:
            pattern = rf"\b{re.escape(name)}\b"

        if re.search(pattern, content_stripped):
            return True

    return False
