"""Authoritative documentation link, symbol, and cross-language sync validation."""

import ast
import json
import os
import re
import sys
from typing import Any

from auditor_lib import resolve_auditor_attr
from auditor_lib.bindings import parse_semantic_verification_report
from auditor_lib.docs_constants import (
    _DOC_IGNORE_SYMBOLS,
    _DOCS_EXCLUDE_DIRS,
    _RUST_SYMBOL_REGEX,
)
from auditor_lib.env import CONJECTURAL_THEOREMS, CORE_THEOREMS, get_repo_root
from verify_metadata import extract_fqns_from_lean_content, strip_comments


def _resolve_docs_manifest_dir(repo_root: str) -> tuple[str, str]:
    cand_staging = os.path.join(repo_root, "docs_manifest.json")
    cand_parent = os.path.abspath(os.path.join(repo_root, "..", "docs_manifest.json"))
    if os.path.exists(cand_staging):
        return cand_staging, repo_root
    return cand_parent, os.path.dirname(cand_parent)


def _build_repo_path_caches(
    manifest_dir: str,
) -> tuple[dict[str, list[str]], dict[str, list[str]]]:
    all_files_cache: dict[str, list[str]] = {}
    all_dirs_cache: dict[str, list[str]] = {}
    for root, dirs, files in os.walk(manifest_dir):
        dirs[:] = [d for d in dirs if d not in _DOCS_EXCLUDE_DIRS]
        for f in files:
            all_files_cache.setdefault(f, []).append(os.path.join(root, f))
        for d in dirs:
            all_dirs_cache.setdefault(d, []).append(os.path.join(root, d))
    return all_files_cache, all_dirs_cache


def _resolve_target_path(
    doc_path: str,
    target: str,
    manifest_dir: str,
    all_files_cache: dict[str, list[str]],
    all_dirs_cache: dict[str, list[str]],
) -> bool:
    target = target.rstrip("/")
    if not target:
        return True
    if os.path.exists(os.path.join(os.path.dirname(doc_path), target)):
        return True
    if os.path.exists(os.path.join(manifest_dir, target.lstrip("/"))):
        return True
    if target.lstrip("/") == "ualbf-project" and os.path.exists(
        os.path.join(manifest_dir, "proof_manifest.json")
    ):
        return True
    if target.lstrip("/").startswith("ualbf-project/"):
        target_stripped = target.lstrip("/")[len("ualbf-project/") :]
        if os.path.exists(os.path.join(manifest_dir, target_stripped)):
            return True
    parent_repo = os.path.dirname(manifest_dir)
    if os.path.exists(os.path.join(parent_repo, target.lstrip("/"))):
        return True
    target_base = os.path.basename(target)
    if (
        target_base in ["profile.json", "checkpoint.json"]
        or f"{target_base}.template" in all_files_cache
    ):
        return True
    normalized_target = target.replace("\\", "/")
    for full_path in all_files_cache.get(target_base, []):
        if full_path.replace("\\", "/").endswith(normalized_target):
            return True
    for full_path in all_dirs_cache.get(target_base, []):
        if full_path.replace("\\", "/").endswith(normalized_target):
            return True
    return False


def _load_docs_to_check(manifest_path: str, manifest_dir: str) -> list[tuple[str, str]]:
    docs_to_check = []
    try:
        with open(manifest_path, encoding="utf-8") as f:
            docs_manifest = json.load(f)
        for key, classification in docs_manifest.items():
            if key == "prefix_rules" or not isinstance(classification, str):
                continue
            cand1 = os.path.join(manifest_dir, key)
            cand2 = os.path.join(os.path.dirname(manifest_dir), key)
            cand3 = (
                os.path.join(manifest_dir, key[len("ualbf-project/") :])
                if key.startswith("ualbf-project/")
                else cand1
            )
            if os.path.exists(cand1):
                doc_path = os.path.abspath(cand1)
            elif os.path.exists(cand3):
                doc_path = os.path.abspath(cand3)
            elif os.path.exists(cand2):
                doc_path = os.path.abspath(cand2)
            else:
                doc_path = os.path.abspath(cand1)
            docs_to_check.append((doc_path, classification))
    except Exception:
        fallback_docs = [
            ("ualbf-project/semantic_verification_report.md", "authoritative"),
            ("ualbf-project/TCB.md", "authoritative"),
            ("ualbf-project/TUNING.md", "authoritative"),
            ("ualbf-project/TODO.md", "informal"),
            ("ualbf-project/rust-engine/README.md", "informal"),
            ("ualbf-project/lean4-proofs/README.md", "informal"),
        ]
        for key, classification in fallback_docs:
            docs_to_check.append(
                (os.path.abspath(os.path.join(manifest_dir, key)), classification)
            )
    return docs_to_check


def _collect_manifest_and_repo_symbols(
    manifest: dict[str, Any], manifest_dir: str
) -> tuple[dict[str, str], set[str], set[str], set[str]]:
    core_theorems = resolve_auditor_attr("CORE_THEOREMS", CORE_THEOREMS)
    conjectural_theorems = resolve_auditor_attr(
        "CONJECTURAL_THEOREMS", CONJECTURAL_THEOREMS
    )

    manifest_thm_statuses: dict[str, str] = {}
    manifest_symbols: set[str] = set()
    for thm in manifest.get("theorems", []):
        name = thm.get("name", "")
        status = thm.get("status", "unverified")
        short_name = name.split(".")[-1]
        manifest_thm_statuses[name] = status
        manifest_thm_statuses[short_name] = status
        manifest_symbols.update((name, short_name))

    for fn in manifest.get("ghost_pruning_bindings", {}):
        manifest_symbols.add(fn)
    for binding in manifest.get("cross_language_bindings", []):
        for sym in binding.get("lean_symbols", []):
            manifest_symbols.update((sym, sym.split(".")[-1]))
        for v_id in binding.get("verus_identifiers", []):
            manifest_symbols.update((v_id, v_id.split("::")[-1]))
        for r_fn in binding.get("rust_functions", []):
            manifest_symbols.update((r_fn, r_fn.split("::")[-1]))

    strict_manifest_symbols: set[str] = set()
    for thm_name in list(core_theorems) + list(conjectural_theorems):
        strict_manifest_symbols.update((thm_name, thm_name.split(".")[-1]))

    valid_symbols = set(manifest_symbols) | set(strict_manifest_symbols)
    for root, dirs, files in os.walk(manifest_dir):
        dirs[:] = [d for d in dirs if d not in _DOCS_EXCLUDE_DIRS]
        for file in files:
            file_path = os.path.join(root, file)
            if file.endswith(".lean"):
                try:
                    with open(file_path, encoding="utf-8") as f:
                        stripped = strip_comments(f.read(), file)
                    for fqn in extract_fqns_from_lean_content(stripped):
                        parts = fqn.split(".")
                        for i in range(len(parts)):
                            sub_fqn = ".".join(parts[i:])
                            valid_symbols.add(sub_fqn)
                            valid_symbols.add(sub_fqn.replace(".", "::"))
                except Exception:
                    pass
            elif file.endswith(".rs"):
                try:
                    with open(file_path, encoding="utf-8") as f:
                        found_syms = _RUST_SYMBOL_REGEX.findall(f.read())
                    file_stem = os.path.splitext(file)[0]
                    parent_dir = os.path.basename(os.path.dirname(file_path))
                    mod_names = set()
                    if file_stem not in ("mod", "main", "lib"):
                        mod_names.add(file_stem)
                    if parent_dir not in ("src", "rust-engine", "ualbf-project", "."):
                        mod_names.add(parent_dir)
                    if (
                        "math" in mod_names
                        or parent_dir == "math"
                        or file_stem == "math_utils"
                    ):
                        mod_names.update(("math", "math_utils"))
                    for sym in found_syms:
                        valid_symbols.add(sym)
                        for mname in mod_names:
                            valid_symbols.add(f"{mname}::{sym}")
                            valid_symbols.add(f"{mname}.{sym}")
                except Exception:
                    pass
            elif file.endswith(".py"):
                try:
                    with open(file_path, encoding="utf-8") as f:
                        tree = ast.parse(f.read(), filename=file_path)
                    for node in ast.walk(tree):
                        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                            valid_symbols.add(node.name)
                except Exception:
                    pass

    try:
        for env_p in (
            os.path.join(manifest_dir, "env_manifest.json"),
            os.path.join(os.path.dirname(manifest_dir), "env_manifest.json"),
        ):
            if os.path.exists(env_p):
                with open(env_p, encoding="utf-8") as emf:
                    valid_symbols.update(json.load(emf).keys())
                break
    except Exception:
        pass

    return (
        manifest_thm_statuses,
        manifest_symbols,
        strict_manifest_symbols,
        valid_symbols,
    )


def _check_backtick_symbol(
    bt: str,
    doc_rel: str,
    line_num: int,
    manifest_thm_statuses: dict[str, str],
    manifest_symbols: set[str],
    valid_symbols: set[str],
    errors: list[str],
) -> None:
    clean_bt = bt.removesuffix("()")
    clean_bt_lower = clean_bt.lower()
    if clean_bt in _DOC_IGNORE_SYMBOLS or clean_bt_lower in _DOC_IGNORE_SYMBOLS:
        return

    if "." in clean_bt or "::" in clean_bt:
        parts = re.split(r"::|\.", clean_bt)
        if any(
            p in _DOC_IGNORE_SYMBOLS or p.lower() in _DOC_IGNORE_SYMBOLS for p in parts
        ):
            return
        dot_path = clean_bt.replace("::", ".")
        colon_path = clean_bt.replace(".", "::")
        thm_status = manifest_thm_statuses.get(clean_bt) or manifest_thm_statuses.get(
            dot_path
        )
        if thm_status is not None and thm_status not in ("proven", "conjectural"):
            errors.append(
                f"[DOC CHECK ERROR] {doc_rel}:{line_num} - Unproven or status-tainted theorem symbol referenced in authoritative documentation: '{bt}' (status: {thm_status})"
            )
            return
        candidates = (
            clean_bt,
            clean_bt_lower,
            dot_path,
            dot_path.lower(),
            colon_path,
            colon_path.lower(),
        )
        if not any(c in manifest_symbols or c in valid_symbols for c in candidates):
            errors.append(
                f"[DOC CHECK ERROR] {doc_rel}:{line_num} - Invalid code symbol: '{bt}'"
            )
    else:
        thm_status = manifest_thm_statuses.get(clean_bt)
        if thm_status is not None and thm_status not in ("proven", "conjectural"):
            errors.append(
                f"[DOC CHECK ERROR] {doc_rel}:{line_num} - Unproven or status-tainted theorem symbol referenced in authoritative documentation: '{bt}' (status: {thm_status})"
            )
            return
        if not any(
            c in manifest_symbols or c in valid_symbols
            for c in (clean_bt, clean_bt_lower)
        ):
            errors.append(
                f"[DOC CHECK ERROR] {doc_rel}:{line_num} - Invalid code symbol: '{bt}'"
            )


def _check_single_doc_file(
    doc_path: str,
    classification: str,
    manifest_dir: str,
    all_files_cache: dict[str, list[str]],
    all_dirs_cache: dict[str, list[str]],
    manifest_thm_statuses: dict[str, str],
    manifest_symbols: set[str],
    strict_manifest_symbols: set[str],
    valid_symbols: set[str],
    errors: list[str],
) -> None:
    if not os.path.exists(doc_path) or not doc_path.endswith(".md"):
        return
    try:
        with open(doc_path, encoding="utf-8") as f:
            lines = f.readlines()
    except Exception:
        return

    doc_rel = os.path.relpath(doc_path, manifest_dir)
    in_code_block = False
    path_exts = (".rs", ".md", ".lean", ".json", ".c", ".h", ".toml", ".tex", ".py")

    for i, line in enumerate(lines):
        if line.strip().startswith("```"):
            in_code_block = not in_code_block
            continue
        if in_code_block:
            continue

        for link in re.findall(r"\[[^\]]+\]\(([^)]+)\)", line):
            if link.startswith("http"):
                continue
            if link.startswith("file:///"):
                errors.append(
                    f"[DOC CHECK ERROR] {doc_rel}:{i + 1} - Invalid file path: '{link}'"
                )
                continue
            target = link.split("#")[0]
            if target and not _resolve_target_path(
                doc_path, target, manifest_dir, all_files_cache, all_dirs_cache
            ):
                errors.append(
                    f"[DOC CHECK ERROR] {doc_rel}:{i + 1} - Invalid file path: '{link}'"
                )

        if classification != "authoritative":
            continue

        line_no_bt = re.sub(r"`[^`]+`", "", line)
        for sym in strict_manifest_symbols:
            if (
                len(sym) > 3
                and sym not in _DOC_IGNORE_SYMBOLS
                and sym.lower() not in _DOC_IGNORE_SYMBOLS
                and sym in line_no_bt
                and re.search(r"\b" + re.escape(sym) + r"\b", line_no_bt)
            ):
                errors.append(
                    f"[DOC CHECK ERROR] {doc_rel}:{i + 1} - Static unquoted symbol reference detected (must use backticks): '{sym}'"
                )

        for bt in re.findall(r"`([^`]+)`", line):
            if "/" in bt or bt.endswith(path_exts):
                target = bt.split("#")[0].split(":")[0]
                if not target or (
                    target in _DOC_IGNORE_SYMBOLS
                    or bt in _DOC_IGNORE_SYMBOLS
                    or os.path.basename(target) in _DOC_IGNORE_SYMBOLS
                ):
                    continue
                if not _resolve_target_path(
                    doc_path, target, manifest_dir, all_files_cache, all_dirs_cache
                ):
                    errors.append(
                        f"[DOC CHECK ERROR] {doc_rel}:{i + 1} - Invalid file path: '{bt}'"
                    )
            elif re.match(r"^[a-zA-Z_][a-zA-Z0-9_::\.]*(?:\(\))?$", bt):
                _check_backtick_symbol(
                    bt,
                    doc_rel,
                    i + 1,
                    manifest_thm_statuses,
                    manifest_symbols,
                    valid_symbols,
                    errors,
                )


def _check_semantic_report_sync(
    manifest: dict[str, Any],
    repo_root: str,
    manifest_dir: str,
    errors: list[str],
) -> None:
    report_path = os.path.join(repo_root, "semantic_verification_report.md")
    if not os.path.exists(report_path):
        report_path = os.path.join(manifest_dir, "semantic_verification_report.md")
    if not (os.path.exists(report_path) and "cross_language_bindings" in manifest):
        return

    manifest_cross = manifest.get("cross_language_bindings", [])
    try:
        parse_fn = resolve_auditor_attr(
            "parse_semantic_verification_report", parse_semantic_verification_report
        )
        parsed_cross = parse_fn(report_path, manifest, repo_root)
        if len(parsed_cross) != len(manifest_cross):
            errors.append(
                f"[DOC CHECK ERROR] semantic_verification_report.md section count ({len(parsed_cross)}) does not match proof_manifest.json cross_language_bindings ({len(manifest_cross)})."
            )
            return
        for p_item, m_item in zip(parsed_cross, manifest_cross, strict=True):
            if p_item.get("section") != m_item.get("section"):
                errors.append(
                    f"[DOC CHECK ERROR] Cross-language binding section title mismatch: '{p_item.get('section')}' vs '{m_item.get('section')}'"
                )
            for field in ("lean_symbols", "verus_identifiers", "rust_functions"):
                if p_item.get(field) != m_item.get(field):
                    errors.append(
                        f"[DOC CHECK ERROR] Cross-language binding {field} mismatch in '{p_item.get('section')}': {p_item.get(field)} vs {m_item.get(field)}"
                    )
    except Exception as ex:
        errors.append(
            f"[DOC CHECK ERROR] Error validating semantic_verification_report.md cross-language bindings: {ex}"
        )


def check_documentation(manifest: dict[str, Any], repo_root: str | None = None) -> bool:
    if repo_root is None:
        repo_root = resolve_auditor_attr("get_repo_root", get_repo_root)()

    manifest_path, manifest_dir = _resolve_docs_manifest_dir(repo_root)
    all_files_cache, all_dirs_cache = _build_repo_path_caches(manifest_dir)
    docs_to_check = _load_docs_to_check(manifest_path, manifest_dir)
    (
        manifest_thm_statuses,
        manifest_symbols,
        strict_manifest_symbols,
        valid_symbols,
    ) = _collect_manifest_and_repo_symbols(manifest, manifest_dir)

    errors: list[str] = []
    for doc_path, classification in docs_to_check:
        _check_single_doc_file(
            doc_path,
            classification,
            manifest_dir,
            all_files_cache,
            all_dirs_cache,
            manifest_thm_statuses,
            manifest_symbols,
            strict_manifest_symbols,
            valid_symbols,
            errors,
        )

    _check_semantic_report_sync(manifest, repo_root, manifest_dir, errors)

    for e in errors:
        print(e, file=sys.stderr)
    return len(errors) == 0
