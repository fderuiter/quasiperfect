#!/usr/bin/env python3
"""
UALBF Literals and Hardcoded Bounds Check
=========================================

This script ensures that specific forbidden hardcoded numeric literals and patterns
are not hardcoded in either Rust source files or Lean proof scripts.
Instead, these values should be read from manifest configurations to prevent
configuration drift. All local testing environments must also conform to this standard.
"""

import json
import os
import re
import sys


def get_rs_files(start_dir):
    rs_files = []
    for root, _, files in os.walk(start_dir):
        for file in files:
            if file.endswith(".rs") and file != "manifest_constants.rs":
                rs_files.append(
                    os.path.relpath(
                        os.path.join(root, file), os.path.dirname(start_dir)
                    )
                )
    return rs_files


FILES_TO_CHECK = get_rs_files(
    os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "rust-engine",
        "src",
    )
)

FORBIDDEN_PATTERNS = [
    r"TARGET_ABUNDANCE\s*:\s*f64",
    r"chunk_size\s*=\s*std::cmp::min\([^,]+,\s*\d+\)",
    r"<<\s*65",
    r"2\.058",
]


def strip_comments(content):
    # Remove block comments
    content = re.sub(r"/-.*?-/", "", content, flags=re.DOTALL)
    # Remove line comments
    content = re.sub(r"--.*", "", content)
    return content


def main():
    project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    monorepo_root = os.path.dirname(project_root)

    lean_search_dirs = [
        os.path.join(monorepo_root, d)
        for d in ("NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search")
        if os.path.isdir(os.path.join(monorepo_root, d))
    ]
    legacy_lean_dir = os.path.join(project_root, "lean4-proofs", "UALBF")
    if os.path.isdir(legacy_lean_dir):
        lean_search_dirs.append(legacy_lean_dir)

    lean_files = []
    for lean_dir in lean_search_dirs:
        for root, _, files in os.walk(lean_dir):
            for file in files:
                if (
                    file.endswith(".lean")
                    and file
                    not in [
                        "ManifestConstants.lean",
                        "Constants.lean",
                        "ExportManifest.lean",
                        "FFI.lean",
                    ]
                    and not re.fullmatch(
                        r"(?:Bound|Div3Omega|Smoothness|SigmaSmoothness)\d+Cert(?:Assembly|Shard\d+)?\.lean",
                        file,
                    )
                ):
                    lean_files.append(os.path.join(root, file))

    manifest_path = os.path.join(project_root, "bounds_manifest.json")
    root_manifest_path = os.path.join(monorepo_root, "manifest.json")
    manifest = None
    if os.path.exists(manifest_path):
        with open(manifest_path, encoding="utf-8") as f:
            manifest = json.load(f)
    elif os.path.exists(root_manifest_path):
        with open(root_manifest_path, encoding="utf-8") as f:
            raw_manifest = json.load(f)
            if isinstance(raw_manifest, dict) and isinstance(
                raw_manifest.get("bounds"), dict
            ):
                manifest = raw_manifest["bounds"]

    bounds = set()

    def extract_bounds(d):
        for v in d.values():
            if isinstance(v, dict):
                extract_bounds(v)
            elif isinstance(v, int) and not isinstance(v, bool):
                bounds.add(str(v))

    if manifest is not None:
        extract_bounds(manifest)
    else:
        print(
            "Note: build-time bounds manifest not yet generated; skipping manifest-bound Lean literal scan.",
            file=sys.stderr,
        )
    # Filter out common utility or offset constants that do not represent target limits or physical thresholds
    ignored_bounds = {
        "0",
        "4",
        "7",
        "8",
        "9",
        "16",
        "35",
        "37",
        "46",
        "128",
        "100000",
        "30",
        "11",
        "3",
        "19",
        "24",
        "1155",
        "5",
        "1",
        "2973",
        "59",
        "61",
        "67",
        "69",
    }
    bounds = bounds - ignored_bounds

    failed = False
    for filepath in FILES_TO_CHECK:
        full_path = os.path.join(project_root, "rust-engine", filepath)
        try:
            with open(full_path, encoding="utf-8") as f:
                content = f.read()
                for pattern in FORBIDDEN_PATTERNS:
                    if re.search(pattern, content):
                        print(
                            f"ERROR: Found forbidden hardcoded literal matching '{pattern}' in {filepath}",
                            file=sys.stderr,
                        )
                        failed = True
        except Exception as e:
            print(f"Failed to read {filepath}: {e}", file=sys.stderr)
            failed = True

    for filepath in lean_files:
        try:
            with open(filepath, encoding="utf-8") as f:
                content = f.read()
                content = strip_comments(content)
                lines = content.split("\n")
                for line_idx, code_line in enumerate(lines):
                    for b in bounds:
                        if b == "15" and re.search(
                            r"(gcd\s*15|∣\s*15|\|\s*15|Coprime\s*15|coprime\s*to\s*15|P14|quadResidues\s*29|16\s*/\s*15|a\s*:=\s*15)",
                            code_line,
                        ):
                            continue
                        if b == "43" and re.search(
                            r"(\{|\[|/|P14|largestPrimeFactor|43\s*≤|<\s*43|quadResidues|quadResiduesNonzero|p\s*:=\s*43|%\s*48\s*=\s*43|hu43)",
                            code_line,
                        ):
                            continue
                        if b == "10000" and "/" in code_line:
                            continue
                        if re.search(r"\b" + b + r"\b", code_line):
                            print(
                                f"ERROR: Found forbidden literal '{b}' from manifest in {filepath}:{line_idx + 1}: {code_line.strip()}",
                                file=sys.stderr,
                            )
                            failed = True
        except Exception as e:
            print(f"Failed to read {filepath}: {e}", file=sys.stderr)
            failed = True

    if failed:
        sys.exit(1)
    else:
        print("Literal check passed.")
        sys.exit(0)


if __name__ == "__main__":
    main()
