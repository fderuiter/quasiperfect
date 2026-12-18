#!/usr/bin/env python3
"""
Dedicated Paper Validation Submodule
=====================================
Validates LaTeX paper sources in ualbf-project/paper/:
  1. Checks \\input{...} file existence.
  2. Extracts \\label{...} anchors and validates \\ref{...}, \\cref{...}, \\Cref{...}, \\pageref{...}, \\autoref{...}.
  3. Validates \\cite{...} references against .bib files (e.g., references.bib).
  4. Validates code file references against repository workspace files.
"""

import argparse
import glob
import json
import os
import re
import sys

_SCRIPTS_DIR = os.path.dirname(os.path.abspath(__file__))
_PROJECT_ROOT = os.path.dirname(_SCRIPTS_DIR)
if _PROJECT_ROOT not in sys.path:
    sys.path.insert(0, _PROJECT_ROOT)

import cert_util
import cli_util


def find_project_roots(
    paper_dir: str | None = None, repo_root: str | None = None
) -> tuple[str, str]:
    """Resolve paper_dir and repo_root paths."""
    if paper_dir is None or repo_root is None:
        current_script = os.path.abspath(__file__)
        scripts_dir = os.path.dirname(current_script)
        project_dir = os.path.dirname(scripts_dir)

        if repo_root is None:
            # If project_dir is ualbf-project, repo_root is project_dir's parent if docs_manifest is there
            if os.path.exists(os.path.join(project_dir, "..", "docs_manifest.json")):
                repo_root = os.path.abspath(os.path.join(project_dir, ".."))
            else:
                repo_root = project_dir

        if paper_dir is None:
            paper_dir = os.path.join(project_dir, "paper")

    return os.path.abspath(paper_dir), os.path.abspath(repo_root)


def strip_tex_line(line: str, in_code_block: bool) -> tuple[str, bool]:
    """
    Strip LaTeX comments and handle code block boundaries (verbatim, lstlisting, minted).
    Returns (cleaned_line, new_in_code_block).
    """
    line_str = line.strip()

    # Check for code block environment changes
    if re.search(r"\\begin\{(?:verbatim|lstlisting|minted)\}", line_str):
        return "", True
    if re.search(r"\\end\{(?:verbatim|lstlisting|minted)\}", line_str):
        return "", False

    if in_code_block:
        return "", True

    # Strip comment lines or inline comments (not preceded by backslash)
    comment_split = re.split(r"(?<!\\)%", line, maxsplit=1)
    cleaned = comment_split[0]
    return cleaned, False


def extract_paper_labels(paper_dir: str) -> set[str]:
    """Extract all \\label{...} anchors from LaTeX files in paper_dir."""
    labels: set[str] = set()
    if not os.path.exists(paper_dir):
        return labels

    tex_files = glob.glob(os.path.join(paper_dir, "**", "*.tex"), recursive=True)
    for tf in tex_files:
        try:
            with open(tf, encoding="utf-8") as f:
                lines = f.readlines()
        except Exception:
            continue

        in_code_block = False
        for line in lines:
            cleaned, in_code_block = strip_tex_line(line, in_code_block)
            if not cleaned or in_code_block:
                continue

            for m in re.findall(r"\\label\{([^}]+)\}", cleaned):
                lbl = m.strip()
                if lbl:
                    labels.add(lbl)

    return labels


def extract_bib_keys(paper_dir: str) -> set[str]:
    """Extract all citation keys from .bib files in paper_dir."""
    keys: set[str] = set()
    if not os.path.exists(paper_dir):
        return keys

    bib_files = glob.glob(os.path.join(paper_dir, "**", "*.bib"), recursive=True)
    for bf in bib_files:
        try:
            with open(bf, encoding="utf-8") as f:
                content = f.read()
        except Exception:
            continue

        for m in re.findall(r"@\w+\s*\{\s*([^,\s]+)", content):
            key = m.strip()
            if key:
                keys.add(key)

    return keys


def extract_paper_refs(paper_dir: str) -> dict[str, list[tuple[str, int, str]]]:
    """
    Extract LaTeX references across paper files:
    Returns dict with keys 'inputs', 'refs', 'cites', 'code_files'.
    Each list item is a tuple: (rel_file_path, line_number, target_string).
    """
    results: dict[str, list[tuple[str, int, str]]] = {
        "inputs": [],
        "refs": [],
        "cites": [],
        "code_files": [],
    }

    if not os.path.exists(paper_dir):
        return results

    tex_files = glob.glob(os.path.join(paper_dir, "**", "*.tex"), recursive=True)
    path_code_pattern = re.compile(
        r"\b([A-Za-z0-9_/-]+\.(?:lean|rs|py|h|c|cpp|toml|json))\b"
    )

    for tf in sorted(tex_files):
        rel_tf = os.path.relpath(tf, paper_dir)
        try:
            with open(tf, encoding="utf-8") as f:
                lines = f.readlines()
        except Exception:
            continue

        in_code_block = False
        for line_no, line in enumerate(lines, start=1):
            cleaned, in_code_block = strip_tex_line(line, in_code_block)
            if not cleaned or in_code_block:
                continue

            # Unescape TeX formatting macros for code file extraction
            cleaned_code = (
                cleaned.replace("\\allowbreak{}", "")
                .replace("\\allowbreak", "")
                .replace("\\_", "_")
            )

            # Extract \input{...}
            for m in re.findall(r"\\input\{([^}]+)\}", cleaned):
                inp = m.strip()
                if inp:
                    results["inputs"].append((rel_tf, line_no, inp))

            # Extract \ref{...}, \cref{...}, \Cref{...}, \pageref{...}, \autoref{...}
            for m in re.findall(
                r"\\(?:c|C)?(?:ref|pageref|autoref)\{([^}]+)\}", cleaned
            ):
                for ref_key in m.split(","):
                    rk = ref_key.strip()
                    if rk:
                        results["refs"].append((rel_tf, line_no, rk))

            # Extract \cite{...}, \cite[...]{...}, \citep{...}, \citeauthor{...}, etc.
            for m in re.findall(
                r"\\cite(?:[a-zA-Z]*)(?:\[[^\]]*\])?\{([^}]+)\}", cleaned
            ):
                for cite_key in m.split(","):
                    ck = cite_key.strip()
                    if ck:
                        results["cites"].append((rel_tf, line_no, ck))

            # Extract code file path references
            for m in path_code_pattern.findall(cleaned_code):
                code_path = m.strip()
                if code_path:
                    results["code_files"].append((rel_tf, line_no, code_path))

    return results


GENERATED_MANIFEST_FILES = {
    "manifest.json",
    "proof_manifest.json",
    "bounds_manifest.json",
}


def is_valid_code_file_path(code_path: str, repo_root: str, paper_dir: str) -> bool:
    """Check if code file reference exists in workspace repository."""
    if os.path.basename(code_path) in GENERATED_MANIFEST_FILES:
        return True

    candidate_bases = [
        repo_root,
        os.path.join(repo_root, "NumberTheory"),
        os.path.join(repo_root, "Quasiperfect"),
        os.path.join(repo_root, "Quasiperfect", "Kernel"),
        os.path.join(repo_root, "QuasiperfectCerts"),
        os.path.join(repo_root, "Search"),
        os.path.join(repo_root, "ualbf-project"),
        os.path.join(repo_root, "ualbf-project", "lean4-proofs", "UALBF"),
        os.path.join(repo_root, "ualbf-project", "lean4-proofs"),
        os.path.join(repo_root, "ualbf-project", "rust-engine", "src"),
        os.path.join(repo_root, "ualbf-project", "rust-engine"),
        paper_dir,
    ]

    normalized_paths = [code_path]
    for prefix, target_dir in (
        ("lean4-proofs/UALBF/Pure/", "NumberTheory/"),
        ("UALBF/Pure/", "NumberTheory/"),
        ("Pure/", "NumberTheory/"),
        ("lean4-proofs/UALBF/QPN/", "Quasiperfect/"),
        ("UALBF/QPN/", "Quasiperfect/"),
        ("QPN/", "Quasiperfect/"),
        ("lean4-proofs/UALBF/Certificate/", "Quasiperfect/Kernel/"),
        ("UALBF/Certificate/", "Quasiperfect/Kernel/"),
        ("Certificate/", "Quasiperfect/Kernel/"),
        ("lean4-proofs/UALBF/Engine/", "Search/"),
        ("UALBF/Engine/", "Search/"),
        ("Engine/", "Search/"),
        ("lean4-proofs/UALBF/", "Search/"),
        ("UALBF/", "Search/"),
    ):
        if code_path.startswith(prefix):
            suffix = code_path[len(prefix) :]
            normalized_paths.append(target_dir + suffix)
            normalized_paths.append("Quasiperfect/Kernel/" + suffix)
            normalized_paths.append("QuasiperfectCerts/" + suffix)

    for candidate_path in normalized_paths:
        for base in candidate_bases:
            target = os.path.normpath(os.path.join(base, candidate_path))
            if os.path.exists(target):
                return True

    # Fallback search by filename within root Lean targets and ualbf-project
    filename = os.path.basename(code_path)
    for search_dir in (
        os.path.join(repo_root, "NumberTheory"),
        os.path.join(repo_root, "Quasiperfect"),
        os.path.join(repo_root, "QuasiperfectCerts"),
        os.path.join(repo_root, "Search"),
        os.path.join(repo_root, "ualbf-project"),
    ):
        if os.path.exists(search_dir):
            for _root, _, files in os.walk(search_dir):
                if filename in files:
                    return True

    return False


GENERATED_PAPER_INPUTS = {
    "telemetry.tex",
    "verification_manifest.tex",
    "results_narrative.tex",
}
GENERATED_PAPER_LABELS: dict[str, set[str]] = {
    "verification_manifest.tex": {
        "tab:module_manifest",
        "tab:verification_manifest",
    },
}

_LEAN_DECL_PATTERN = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|axiom)\s+([A-Za-z_][A-Za-z0-9_']*)"
)
_LEAN_THEOREM_PREFIXES = ("UALBF.", "lemma_", "thm_", "qpn_")
_LEAN_THEOREM_SUFFIXES = (
    "_sound",
    "_soundness",
    "_bound",
    "_spec",
    "_bezout",
    "_obstruction",
    "_inclusion",
    "_starvation",
    "_certificate",
    "_ceiling",
    "_exclusion",
    "_eq_sigma",
)


def _is_lean_theorem_token(token: str) -> bool:
    """Return True if a backticked or \\texttt{...} token looks like a UALBF Lean theorem name."""
    if not token or any(
        ch in token for ch in (" ", "~", "/", "[", "]", "(", ")", "@", ":")
    ):
        return False
    if token.startswith(("-", "Nat.", "Int.", "Finset.", "Real.", "Rat.")):
        return False
    if re.search(r"\.(?:lean|rs|py|h|c|cpp|toml|json|tex|bib)$", token):
        return False
    return token.startswith(_LEAN_THEOREM_PREFIXES) or token.endswith(
        _LEAN_THEOREM_SUFFIXES
    )


def load_known_lean_symbols(repo_root: str) -> tuple[set[str], bool]:
    """Load known Lean theorem/declaration names from proof_manifest.json and lean4-proofs/UALBF/.

    Returns (known_symbols, has_lean_sources) where has_lean_sources is True if at least one
    manifest or Lean source directory was found.
    """
    symbols: set[str] = set()
    has_sources = False

    manifest_candidates = [
        os.path.join(repo_root, "manifest.json"),
        os.path.join(repo_root, "proof_manifest.json"),
        os.path.join(repo_root, "ualbf-project", "proof_manifest.json"),
    ]
    for mpath in manifest_candidates:
        if os.path.exists(mpath):
            has_sources = True
            try:
                with open(mpath, encoding="utf-8") as f:
                    data = json.load(f)
                for thm in data.get("theorems", []):
                    if isinstance(thm, dict) and isinstance(thm.get("name"), str):
                        full_name = thm["name"].strip()
                        if full_name:
                            symbols.add(full_name)
                            if "." in full_name:
                                symbols.add(full_name.rsplit(".", 1)[-1])
            except (OSError, json.JSONDecodeError, ValueError):
                pass
            break

    root_lean_targets = [
        os.path.join(repo_root, d)
        for d in ("NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search")
        if os.path.isdir(os.path.join(repo_root, d))
    ]
    lean_dir_candidates = root_lean_targets + [
        os.path.join(repo_root, "lean4-proofs", "UALBF"),
        os.path.join(repo_root, "ualbf-project", "lean4-proofs", "UALBF"),
    ]
    ns_open_re = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
    ns_end_re = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
    for lean_dir in lean_dir_candidates:
        if os.path.isdir(lean_dir):
            has_sources = True
            for root_dir, _, files in os.walk(lean_dir):
                for fname in files:
                    if not fname.endswith(".lean"):
                        continue
                    fpath = os.path.join(root_dir, fname)
                    rel_mod = os.path.relpath(fpath, lean_dir)[:-5].replace(os.sep, ".")
                    mod_prefix = f"UALBF.{rel_mod}"
                    ns_stack: list[str] = []
                    try:
                        with open(fpath, encoding="utf-8") as f:
                            for line in f:
                                m_ns = ns_open_re.match(line)
                                if m_ns:
                                    ns_stack.append(m_ns.group(1))
                                    continue
                                m_end = ns_end_re.match(line)
                                if (
                                    m_end
                                    and ns_stack
                                    and ns_stack[-1] == m_end.group(1)
                                ):
                                    ns_stack.pop()
                                    continue
                                m = _LEAN_DECL_PATTERN.match(line)
                                if m:
                                    decl_name = m.group(1)
                                    symbols.add(decl_name)
                                    symbols.add(f"{mod_prefix}.{decl_name}")
                                    if ns_stack:
                                        symbols.add(f"{'.'.join(ns_stack)}.{decl_name}")
                    except OSError:
                        continue

    return symbols, has_sources


def extract_paper_theorem_refs(paper_dir: str) -> list[tuple[str, int, str]]:
    """Extract backticked and \\texttt{...} Lean theorem name references from paper .tex files."""
    refs: list[tuple[str, int, str]] = []
    if not os.path.exists(paper_dir):
        return refs

    tex_files = glob.glob(os.path.join(paper_dir, "**", "*.tex"), recursive=True)
    for tf in sorted(tex_files):
        if (
            os.path.basename(tf) in GENERATED_PAPER_INPUTS
            or os.path.basename(tf) == "lean-setup.tex"
        ):
            continue
        rel_tf = os.path.relpath(tf, paper_dir)
        try:
            with open(tf, encoding="utf-8") as f:
                lines = f.readlines()
        except Exception:
            continue

        in_code_block = False
        for line_no, line in enumerate(lines, start=1):
            cleaned, in_code_block = strip_tex_line(line, in_code_block)
            if not cleaned or in_code_block:
                continue

            cleaned_unescaped = (
                cleaned.replace("\\allowbreak{}", "")
                .replace("\\allowbreak", "")
                .replace("\\_", "_")
            )

            for match in re.findall(r"\\texttt\{([^}]+)\}", cleaned_unescaped):
                tok = match.strip()
                if _is_lean_theorem_token(tok):
                    refs.append((rel_tf, line_no, tok))

            for match in re.findall(r"`([^`]+)`", cleaned_unescaped):
                tok = match.strip()
                if _is_lean_theorem_token(tok):
                    refs.append((rel_tf, line_no, tok))

    return refs


def validate_paper_sources(
    paper_dir: str | None = None, repo_root: str | None = None
) -> bool:
    """
    Validate all LaTeX paper source files in paper_dir against workspace repo_root.
    Checks:
      - \\input{...} targets exist
      - Section anchors (\\ref, \\cref, \\Cref, etc.) resolve to \\label{...} anchors
      - \\cite{...} keys resolve to .bib entries
      - Code file paths exist in workspace
    """
    paper_dir_abs, repo_root_abs = find_project_roots(paper_dir, repo_root)

    if not os.path.exists(paper_dir_abs):
        print(f"Error: Paper directory '{paper_dir_abs}' not found.", file=sys.stderr)
        return False

    telemetry_path = os.path.join(paper_dir_abs, "telemetry.tex")
    verification_path = os.path.join(paper_dir_abs, "verification_manifest.tex")
    if not (os.path.exists(telemetry_path) and os.path.exists(verification_path)):
        unified_manifest = os.path.join(repo_root_abs, "manifest.json")
        if os.path.exists(unified_manifest):
            manifest_path = unified_manifest
            bounds_path = unified_manifest
        else:
            manifest_path = os.path.join(repo_root_abs, "proof_manifest.json")
            if not os.path.exists(manifest_path):
                manifest_path = os.path.join(
                    repo_root_abs, "ualbf-project", "proof_manifest.json"
                )
            bounds_path = os.path.join(repo_root_abs, "bounds_manifest.json")
            if not os.path.exists(bounds_path):
                bounds_path = os.path.join(
                    repo_root_abs, "ualbf-project", "bounds_manifest.json"
                )

        if os.path.exists(manifest_path) and os.path.exists(bounds_path):
            try:
                import verify_paper_sync

                verify_paper_sync.generate_paper_macros(
                    manifest_path, bounds_path, paper_dir_abs
                )
            except (
                ImportError,
                cli_util.CLIInputError,
                cert_util.CertificateError,
                OSError,
            ):
                pass

    labels = extract_paper_labels(paper_dir_abs)
    for generated_file, generated_labels in GENERATED_PAPER_LABELS.items():
        if not os.path.exists(os.path.join(paper_dir_abs, generated_file)):
            labels |= generated_labels
    bib_keys = extract_bib_keys(paper_dir_abs)
    refs_data = extract_paper_refs(paper_dir_abs)

    valid = True

    # 1. Validate \input{...} references
    for rel_tf, line_no, inp_path in refs_data["inputs"]:
        target_exact = os.path.join(paper_dir_abs, inp_path)
        target_tex = (
            target_exact if target_exact.endswith(".tex") else target_exact + ".tex"
        )

        containing_dir = os.path.dirname(os.path.join(paper_dir_abs, rel_tf))
        rel_exact = os.path.join(containing_dir, inp_path)
        rel_tex = rel_exact if rel_exact.endswith(".tex") else rel_exact + ".tex"

        # Build outputs regenerated from the manifests by the paper build; a
        # checkout without the native verification library cannot produce them.
        is_generated = os.path.basename(target_tex) in GENERATED_PAPER_INPUTS
        if not (
            is_generated
            or os.path.exists(target_exact)
            or os.path.exists(target_tex)
            or os.path.exists(rel_exact)
            or os.path.exists(rel_tex)
        ):
            print(
                f"Error: Broken \\input reference in '{rel_tf}:{line_no}': target '{inp_path}' not found.",
                file=sys.stderr,
            )
            valid = False

    # 2. Validate \ref / \cref / \Cref section anchors
    for rel_tf, line_no, ref_key in refs_data["refs"]:
        if ref_key not in labels:
            print(
                f"Error: Broken section anchor reference in '{rel_tf}:{line_no}': label '{ref_key}' not found.",
                file=sys.stderr,
            )
            valid = False

    # 3. Validate \cite citation keys
    for rel_tf, line_no, cite_key in refs_data["cites"]:
        if cite_key not in bib_keys:
            print(
                f"Error: Broken bibliography reference in '{rel_tf}:{line_no}': citation key '{cite_key}' not found.",
                file=sys.stderr,
            )
            valid = False

    # 4. Validate code file references
    for rel_tf, line_no, code_path in refs_data["code_files"]:
        if not is_valid_code_file_path(code_path, repo_root_abs, paper_dir_abs):
            print(
                f"Error: Broken code file reference in '{rel_tf}:{line_no}': file '{code_path}' not found in repository workspace.",
                file=sys.stderr,
            )
            valid = False

    # 5. Validate cited Lean 4 theorem names against proof_manifest.json / lean4-proofs/UALBF/
    known_lean_symbols, has_lean_sources = load_known_lean_symbols(repo_root_abs)
    if has_lean_sources:
        for rel_tf, line_no, thm_name in extract_paper_theorem_refs(paper_dir_abs):
            if thm_name not in known_lean_symbols:
                print(
                    f"Error: Unknown Lean 4 theorem reference in '{rel_tf}:{line_no}': '{thm_name}' not found in proof_manifest.json or lean4-proofs/UALBF/.",
                    file=sys.stderr,
                )
                valid = False

    if valid:
        print("Paper source validation passed successfully.")

    return valid


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse CLI arguments for validate_paper.py."""
    parser = argparse.ArgumentParser(
        description=(
            "Validate LaTeX paper sources: \\input targets, section \\label/\\ref "
            "anchors, bibliography \\cite keys, and repository code file references."
        )
    )
    parser.add_argument(
        "paper_dir",
        nargs="?",
        default=None,
        help="Optional path to the LaTeX paper directory (defaults to ualbf-project/paper).",
    )
    parser.add_argument(
        "repo_root",
        nargs="?",
        default=None,
        help="Optional path to the repository root directory.",
    )
    return parser.parse_args(argv)


def _run_cli(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        paper_dir, repo_root = find_project_roots(args.paper_dir, args.repo_root)
        ok = validate_paper_sources(paper_dir, repo_root)
    except (ImportError, ValueError, KeyError, json.JSONDecodeError, OSError) as exc:
        raise cli_util.CLIInputError(f"Error: {exc}") from exc
    sys.exit(0 if ok else 1)


def main(argv: list[str] | None = None) -> None:
    cli_util.run_cli(lambda: _run_cli(argv))


if __name__ == "__main__":
    main()
