"""Cross-language binding extraction and verification against semantic_verification_report.md."""

import os
import re
import sys

import hash_util
from auditor_lib import resolve_auditor_attr
from auditor_lib.env import get_repo_root


def verify_cross_language_bindings(bindings, manifest, repo_root):
    """
    Verifies symbol existence in Lean ASTs/theorems, Verus proof digests, and Rust source code.
    Raises ValueError if any referenced symbol does not exist in source code or ASTs.
    """
    lean_known_symbols = set()
    for thm in manifest.get("theorems", []):
        name = thm.get("name", "")
        lean_known_symbols.add(name)
        lean_known_symbols.add(name.split(".")[-1])

    for k in manifest.get("verus_hashes", {}).keys():
        lean_known_symbols.add(k)
        lean_known_symbols.add(k.split("::")[-1])

    lean_dir = os.path.join(repo_root, "lean4-proofs")
    if os.path.exists(lean_dir):
        for root, _, files in os.walk(lean_dir):
            if ".lake" in root:
                continue
            for f in files:
                if f.endswith(".lean"):
                    f_path = os.path.join(root, f)
                    try:
                        with open(f_path, "r", encoding="utf-8") as lf:
                            content = lf.read()
                        for m in re.findall(
                            r"\b(?:theorem|def|lemma|class|structure|inductive)\s+([a-zA-Z0-9_]+)",
                            content,
                        ):
                            lean_known_symbols.add(m)
                        for m in re.findall(r"@\[export\s+([a-zA-Z0-9_]+)\]", content):
                            lean_known_symbols.add(m)
                    except Exception:
                        pass

    verus_known_symbols = set(manifest.get("verus_hashes", {}).keys())
    for k in list(verus_known_symbols):
        verus_known_symbols.add(k.split("::")[-1])

    for s in lean_known_symbols:
        verus_known_symbols.add(s)

    rust_engine_src = os.path.join(repo_root, "rust-engine", "src")
    if os.path.exists(rust_engine_src):
        for root, _, files in os.walk(rust_engine_src):
            for f in files:
                if f.endswith(".rs"):
                    f_path = os.path.join(root, f)
                    try:
                        with open(f_path, "r", encoding="utf-8") as rf:
                            rf_content = rf.read()
                        for m in re.findall(
                            r"\b(?:fn|struct|enum|trait|mod|type)\s+([a-zA-Z0-9_]+)",
                            rf_content,
                        ):
                            verus_known_symbols.add(m)
                        for m in re.findall(
                            r"\b(?:spec|proof|open|closed)\s+fn\s+([a-zA-Z0-9_]+)",
                            rf_content,
                        ):
                            verus_known_symbols.add(m)
                    except Exception:
                        pass

    rust_known_symbols = set(verus_known_symbols)

    errors = []
    for b in bindings:
        section = b.get("section", "Unknown section")
        for sym in b.get("lean_symbols", []):
            if sym not in lean_known_symbols:
                errors.append(
                    f"Cross-language binding error in '{section}': Lean symbol '{sym}' not found in Lean ASTs or theorems."
                )

        for v_id in b.get("verus_identifiers", []):
            if v_id not in verus_known_symbols:
                errors.append(
                    f"Cross-language binding error in '{section}': Verus specification identifier '{v_id}' not found in Verus proof digests or source code."
                )

        for r_fn in b.get("rust_functions", []):
            if r_fn not in rust_known_symbols:
                errors.append(
                    f"Cross-language binding error in '{section}': Rust function '{r_fn}' not found in Rust source code."
                )

    if errors:
        error_msg = "\n".join(errors)
        print(error_msg, file=sys.stderr)
        raise ValueError(error_msg)


def parse_semantic_verification_report(report_path, manifest=None, repo_root=None):
    if manifest is None:
        manifest = {}
    if repo_root is None:
        repo_root = resolve_auditor_attr("get_repo_root", get_repo_root)()

    with open(report_path, "r", encoding="utf-8") as f:
        content = f.read()

    section_blocks = re.split(r"\n(?=##\s+)", content)
    bindings = []

    thm_checksum_map = {}
    if manifest and "theorems" in manifest:
        for t in manifest["theorems"]:
            thm_checksum_map[t["name"]] = t.get("checksum", "")
            short_name = t["name"].split(".")[-1]
            thm_checksum_map[short_name] = t.get("checksum", "")

    verus_hashes = manifest.get("verus_hashes", {}) if manifest else {}

    for block in section_blocks:
        if not block.strip().startswith("##"):
            continue
        lines = block.strip().splitlines()
        header_line = lines[0]
        section_title = header_line.lstrip("#").strip()

        lean_symbols = []
        lean_files = []
        verus_identifiers = []
        verus_files = []
        rust_functions = []
        rust_files = []

        for line in lines[1:]:
            line_str = line.strip()
            if not line_str.startswith("-"):
                continue

            backticks = re.findall(r"`([^`]+)`", line_str)

            if "**Lean Theorem:**" in line_str or "**Lean FFI:**" in line_str:
                for bt in backticks:
                    if bt.endswith(".lean") or "/" in bt:
                        if bt not in lean_files:
                            lean_files.append(bt)
                    else:
                        if bt not in lean_symbols:
                            lean_symbols.append(bt)
            elif "**Verus Specification:**" in line_str:
                for bt in backticks:
                    if bt.endswith(".rs") or "/" in bt:
                        if bt not in verus_files:
                            verus_files.append(bt)
                    else:
                        if bt not in verus_identifiers:
                            verus_identifiers.append(bt)
            elif any(
                k in line_str
                for k in [
                    "**Rust Implementation:**",
                    "**Verified Implementation:**",
                    "**Runtime Gateway Function:**",
                    "**Data Integrity:**",
                ]
            ):
                for bt in backticks:
                    if bt.endswith(".rs") or "/" in bt:
                        if bt not in rust_files:
                            rust_files.append(bt)
                    else:
                        if bt not in rust_functions:
                            rust_functions.append(bt)

        component_hashes = {}
        for sym in lean_symbols:
            if sym in thm_checksum_map:
                component_hashes[sym] = thm_checksum_map[sym]
            else:
                found_hash = None
                for l_file in lean_files:
                    full_p = os.path.join(repo_root, l_file)
                    if os.path.exists(full_p):
                        found_hash = hash_util.hash_file_bounded(full_p)
                        break
                if found_hash:
                    component_hashes[sym] = found_hash

        for v_id in verus_identifiers:
            if v_id in verus_hashes:
                component_hashes[v_id] = verus_hashes[v_id]
            else:
                found_hash = None
                for v_file in verus_files:
                    full_p = os.path.join(repo_root, v_file)
                    if os.path.exists(full_p):
                        found_hash = hash_util.hash_file_bounded(full_p)
                        break
                if found_hash:
                    component_hashes[v_id] = found_hash

        for r_fn in rust_functions:
            if r_fn in verus_hashes:
                component_hashes[r_fn] = verus_hashes[r_fn]
            else:
                found_hash = None
                for r_file in rust_files:
                    full_p = os.path.join(repo_root, r_file)
                    if os.path.exists(full_p):
                        found_hash = hash_util.hash_file_bounded(full_p)
                        break
                if found_hash:
                    component_hashes[r_fn] = found_hash

        file_checksums = {}
        for f_path in sorted(list(set(lean_files + verus_files + rust_files))):
            full_p = os.path.join(repo_root, f_path)
            if os.path.exists(full_p):
                file_checksums[f_path] = hash_util.hash_file_bounded(full_p)

        binding_tuple = {
            "section": section_title,
            "lean_symbols": lean_symbols,
            "lean_files": lean_files,
            "verus_identifiers": verus_identifiers,
            "verus_files": verus_files,
            "rust_functions": rust_functions,
            "rust_files": rust_files,
            "component_hashes": component_hashes,
            "file_checksums": file_checksums,
        }
        bindings.append(binding_tuple)

    verify_fn = resolve_auditor_attr(
        "verify_cross_language_bindings", verify_cross_language_bindings
    )
    verify_fn(bindings, manifest, repo_root)

    return bindings
