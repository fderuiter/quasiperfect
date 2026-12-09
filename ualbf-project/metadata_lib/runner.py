"""Decomposed verification stages and orchestration for verify_metadata."""

import os
import re
import sys
from pathlib import Path
from typing import Any

import cli_util

from metadata_lib.allowlist import build_dynamic_allowlist, get_all_repo_paths
from metadata_lib.backticks import (
    SUPERSCRIPTS,
    extract_backticks_with_lines,
    extract_code_constructs,
    find_leaf_parameters,
    get_nested_value,
    get_parameter_candidates,
    is_backtick_valid,
    is_parameter_documented,
    verify_module_readme_references,
)
from metadata_lib.lean_scan import (
    find_construct,
    strip_comments,
    validate_axiomatic_bounds_manifest,
)


def _check_code_references(base_dir: str, manifest: dict[str, Any]) -> int:
    """Stage 1: Verify code references and listed code constructs in manifest documents."""
    errors = 0
    for doc in manifest.get("documents", []):
        doc_file = os.path.join(base_dir, doc["file"])
        if not os.path.exists(doc_file):
            print(f"Error: Document {doc['file']} not found.")
            errors += 1
            continue

        with open(doc_file, encoding="utf-8") as df:
            doc_content = df.read()

        for ref in doc.get("code_references", []):
            marker = ref["marker"]
            target = ref["target"]
            target_path = os.path.join(base_dir, target)

            if not os.path.exists(target_path):
                with open(doc_file, encoding="utf-8") as df_lines:
                    for line_no, line in enumerate(df_lines, 1):
                        if marker in line:
                            print(
                                f"Error in {doc['file']}:{line_no}: Referenced code construct '{target}' is missing or renamed."
                            )
                            errors += 1
                if marker not in doc_content:
                    print(
                        f"Error in {doc['file']}: Marker '{marker}' not found, but it was supposed to point to '{target}'."
                    )
                    errors += 1
            else:
                if marker not in doc_content:
                    print(
                        f"Error in {doc['file']}: Marker '{marker}' not found in document."
                    )
                    errors += 1

                if "code_constructs" in ref:
                    try:
                        with open(target_path, encoding="utf-8") as tf:
                            target_content = tf.read()
                        stripped_content = strip_comments(target_content, target)
                    except Exception as e:
                        print(f"Error reading target file {target}: {e}")
                        errors += 1
                        continue

                    for construct in ref["code_constructs"]:
                        if not find_construct(stripped_content, construct, target):
                            line_found = False
                            with open(doc_file, encoding="utf-8") as df_lines:
                                for line_no, line in enumerate(df_lines, 1):
                                    if marker in line:
                                        print(
                                            f"Error in {doc['file']}:{line_no}: Referenced code construct '{construct}' is missing or renamed in '{target}'."
                                        )
                                        errors += 1
                                        line_found = True
                                        break
                            if not line_found:
                                print(
                                    f"Error in {doc['file']}: Referenced code construct '{construct}' is missing or renamed in '{target}'."
                                )
                                errors += 1
    return errors


def _check_hardcoded_metrics(base_dir: str, manifest: dict[str, Any]) -> int:
    """Stage 2: Verify hardcoded metric claims in documentation match source manifests."""
    errors = 0
    for metric in manifest.get("hardcoded_metrics", []):
        doc_file = os.path.join(base_dir, metric["file"])
        if not os.path.exists(doc_file):
            print(f"Error: Document {metric['file']} not found.")
            errors += 1
            continue

        with open(doc_file, encoding="utf-8") as df_lines:
            lines = df_lines.readlines()

        for check in metric.get("checks", []):
            regex = re.compile(check["regex"])
            source_file = os.path.join(base_dir, check["source"])

            if not os.path.exists(source_file):
                print(f"Error: Source manifest {check['source']} not found.")
                errors += 1
                continue

            source_data = cli_util.load_json_file(
                source_file,
                description=f"metric source manifest '{check['source']}'",
                require_object=True,
            )

            expected_val = str(get_nested_value(source_data, check["json_path"]))

            for line_no, line in enumerate(lines, 1):
                m = regex.search(line)
                if m:
                    actual_val = m.group(1)
                    if actual_val != expected_val:
                        print(
                            f"Error in {metric['file']}:{line_no}: Hardcoded metric '{actual_val}' conflicts with manifest value '{expected_val}'."
                        )
                        errors += 1
    return errors


def _check_bounds_parameter_docs(
    base_dir: str, manifest: dict[str, Any], leaf_params: list[str]
) -> int:
    """Stage 3: Verify every leaf parameter in bounds_manifest.json is mapped and documented."""
    errors = 0
    parameter_mappings = manifest.get("parameter_mappings", {})
    doc_contents: dict[str, str] = {}

    for param_path in leaf_params:
        if param_path not in parameter_mappings:
            print(
                f"Error: Parameter '{param_path}' from bounds manifest has no mapping in metadata_manifest.json's 'parameter_mappings'."
            )
            errors += 1
            continue

        doc_file_rel = parameter_mappings[param_path]
        doc_file_abs = os.path.join(base_dir, doc_file_rel)

        if not os.path.exists(doc_file_abs):
            print(
                f"Error: Document '{doc_file_rel}' mapped for parameter '{param_path}' does not exist."
            )
            errors += 1
            continue

        if doc_file_rel not in doc_contents:
            with open(doc_file_abs, encoding="utf-8") as df:
                doc_contents[doc_file_rel] = df.read()

        doc_content = doc_contents[doc_file_rel]
        candidates = get_parameter_candidates(param_path)

        if not is_parameter_documented(doc_content, candidates):
            print(
                f"Error: Parameter '{param_path}' (expected as one of {candidates}) is missing from its expected documentation path '{doc_file_rel}'."
            )
            errors += 1

    return errors


def _check_manifest_constants_sync(base_dir: str, bounds_data: dict[str, Any]) -> int:
    """Stage 4: Verify conjectural and search bounds constants in ManifestConstants.lean match bounds_manifest.json."""
    errors = 0
    manifest_constants_path = os.path.join(
        base_dir, "lean4-proofs", "UALBF", "ManifestConstants.lean"
    )
    if not os.path.exists(manifest_constants_path):
        return 0

    with open(manifest_constants_path, encoding="utf-8") as f:
        constants_content = f.read()

    trial_limit_match = re.search(
        r"def TRIAL_DIVISION_LIMIT\s*:\s*Nat\s*:=\s*(\d+)",
        constants_content,
    )
    if trial_limit_match:
        lean_trial_limit = int(trial_limit_match.group(1))
        json_trial_limit = (
            bounds_data.get("search_bounds", {})
            .get("trial_division_limit", {})
            .get("value")
        )
        if json_trial_limit is None:
            print(
                "Error: trial_division_limit missing from bounds_manifest.json search_bounds."
            )
            errors += 1
        elif lean_trial_limit != json_trial_limit:
            print(
                f"Error: TRIAL_DIVISION_LIMIT mismatch! Lean: {lean_trial_limit}, JSON: {json_trial_limit}"
            )
            errors += 1
    else:
        print("Error: Could not parse TRIAL_DIVISION_LIMIT from ManifestConstants.lean")
        errors += 1

    active_match = re.search(
        r"def CONJECTURAL_ACTIVE\s*:\s*Bool\s*:=\s*(true|false)",
        constants_content,
    )
    name_match = re.search(
        r"def CONJECTURE_NAME\s*:\s*String\s*:=\s*\"(.*?)\"", constants_content
    )
    ceiling_match = re.search(
        r"def CONJECTURAL_MAX_LOG10_CEILING\s*:\s*Nat\s*:=\s*(\d+)",
        constants_content,
    )

    if active_match and name_match and ceiling_match:
        lean_active = active_match.group(1) == "true"
        lean_name = name_match.group(1)
        lean_ceiling = int(ceiling_match.group(1))

        json_conjectural = bounds_data.get("conjectural_bounds", {})
        json_active = json_conjectural.get("active", False)
        json_name = json_conjectural.get("conjecture_name", "")
        json_ceiling = json_conjectural.get("target_max_log10_ceiling", 0)

        if lean_active != json_active:
            print(
                f"Error: CONJECTURAL_ACTIVE mismatch! Lean: {lean_active}, JSON: {json_active}"
            )
            errors += 1
        if lean_name != json_name:
            print(
                f"Error: CONJECTURE_NAME mismatch! Lean: '{lean_name}', JSON: '{json_name}'"
            )
            errors += 1
        if lean_ceiling != json_ceiling:
            print(
                f"Error: CONJECTURAL_MAX_LOG10_CEILING mismatch! Lean: {lean_ceiling}, JSON: {json_ceiling}"
            )
            errors += 1
    else:
        print(
            "Error: Could not parse all conjectural constants from ManifestConstants.lean"
        )
        errors += 1

    return errors


def _check_docs_manifest_promotion(base_dir: str) -> int:
    """Stage A: Verify core README files are registered as authoritative in docs_manifest.json."""
    errors = 0
    docs_manifest_path = os.path.join(os.path.dirname(base_dir), "docs_manifest.json")
    if not os.path.exists(docs_manifest_path):
        return 0

    docs_manifest = cli_util.load_json_file(
        docs_manifest_path, description="docs manifest", require_object=True
    )
    for req_doc in (
        "README.md",
        "ualbf-project/lean4-proofs/README.md",
        "ualbf-project/rust-engine/README.md",
    ):
        if docs_manifest.get(req_doc) != "authoritative":
            print(
                f"Error: {req_doc} must be registered as 'authoritative' in docs_manifest.json."
            )
            errors += 1
    return errors


def _check_readme_search_target(
    base_dir: str, bounds_data: dict[str, Any], bounds_manifest_path: str
) -> int:
    """Stage B: Verify root README search target matches bounds_manifest.json."""
    errors = 0
    search_bounds = bounds_data.get("search_bounds")
    if not isinstance(search_bounds, dict):
        raise cli_util.CLIInputError(
            f"ERROR: Missing or invalid key path 'search_bounds' in bounds manifest '{bounds_manifest_path}'."
        )
    target_max_entry = search_bounds.get("target_max_log10")
    if not isinstance(target_max_entry, dict) or "value" not in target_max_entry:
        raise cli_util.CLIInputError(
            f"ERROR: Missing required key path 'search_bounds.target_max_log10.value' in bounds manifest '{bounds_manifest_path}'."
        )
    target_max_log10 = target_max_entry["value"]
    readme_path = os.path.join(os.path.dirname(base_dir), "README.md")
    if os.path.exists(readme_path):
        with open(readme_path, encoding="utf-8") as f:
            readme_content = f.read()
        search_target_pattern = re.compile(r"Search toward 10([⁰¹²³⁴⁵⁶⁷⁸⁹]+)")
        matches = search_target_pattern.findall(readme_content)
        for m in matches:
            val = int("".join(SUPERSCRIPTS[c] for c in m))
            if val != target_max_log10:
                print(
                    f"Error: README.md states a search target of 10^{val}, but bounds_manifest.json target_max_log10 is {target_max_log10}."
                )
                errors += 1
        if not matches:
            print(
                'Error: Could not find the "Search toward 10^..." row in the root README.md.'
            )
            errors += 1
    return errors


def _check_module_readmes(base_dir: str) -> int:
    """Stage C: Verify sub-module README backticked source references exist."""
    errors = 0
    lean_dir = os.path.join(base_dir, "lean4-proofs")
    lean_readme_path = os.path.join(lean_dir, "README.md")
    for ref_err in verify_module_readme_references(
        lean_readme_path, lean_dir, (".lean", ".rs")
    ):
        print(ref_err)
        errors += 1

    rust_dir = os.path.join(base_dir, "rust-engine")
    rust_readme_path = os.path.join(rust_dir, "README.md")
    for ref_err in verify_module_readme_references(
        rust_readme_path, rust_dir, (".rs", ".lean")
    ):
        print(ref_err)
        errors += 1
    return errors


def _check_readme_backticks(base_dir: str, leaf_params: list[str]) -> int:
    """Stage D: Validate all inline backticked items across authoritative READMEs."""
    errors = 0
    repo_root = os.path.dirname(base_dir)
    repo_paths = get_all_repo_paths(repo_root)
    code_constructs = extract_code_constructs(base_dir)

    valid_params = build_dynamic_allowlist(repo_root)
    for param in leaf_params:
        valid_params.update(get_parameter_candidates(param))

    env_manifest_path = os.path.join(repo_root, "env_manifest.json")
    if os.path.exists(env_manifest_path):
        env_manifest_data = cli_util.load_json_file(
            env_manifest_path,
            description="environment manifest",
            require_object=True,
        )
        for env_key, env_meta in env_manifest_data.items():
            valid_params.add(env_key)
            env_default = env_meta.get("default")
            if env_default is None:
                valid_params.add("null")
            elif isinstance(env_default, bool):
                valid_params.add("true" if env_default else "false")
            else:
                valid_params.add(str(env_default))

    readme_files_to_check = [
        os.path.join(repo_root, "README.md"),
        os.path.join(base_dir, "lean4-proofs", "README.md"),
        os.path.join(base_dir, "rust-engine", "README.md"),
    ]

    for rf_path in readme_files_to_check:
        if not os.path.exists(rf_path):
            continue
        rel_rf_path = os.path.relpath(rf_path, repo_root)
        backticked_items = extract_backticks_with_lines(rf_path)
        for item, line_no in backticked_items:
            if not is_backtick_valid(item, repo_paths, code_constructs, valid_params):
                print(
                    f"Error in {rel_rf_path}:{line_no}: Broken code reference or invalid backticked item `{item}`."
                )
                errors += 1
    return errors


def run_verification(base_dir: str | None = None) -> None:
    """Execute all metadata verification stages and exit 1 if any errors are detected."""
    if base_dir is None:
        base_dir = str(Path(__file__).resolve().parent.parent)
    manifest_path = os.path.join(base_dir, "metadata_manifest.json")

    manifest = cli_util.load_json_file(
        manifest_path, description="metadata manifest", require_object=True
    )

    errors = 0
    errors += _check_code_references(base_dir, manifest)
    errors += _check_hardcoded_metrics(base_dir, manifest)

    bounds_manifest_path = os.path.join(base_dir, "bounds_manifest.json")
    if not os.path.exists(bounds_manifest_path):
        print(f"Error: {bounds_manifest_path} not found.")
        errors += 1
    else:
        bounds_data = cli_util.load_json_file(
            bounds_manifest_path, description="bounds manifest", require_object=True
        )
        errors += validate_axiomatic_bounds_manifest(base_dir, bounds_data)
        leaf_params = find_leaf_parameters(bounds_data)
        errors += _check_bounds_parameter_docs(base_dir, manifest, leaf_params)
        errors += _check_manifest_constants_sync(base_dir, bounds_data)
        errors += _check_docs_manifest_promotion(base_dir)
        errors += _check_readme_search_target(
            base_dir, bounds_data, bounds_manifest_path
        )
        errors += _check_module_readmes(base_dir)
        errors += _check_readme_backticks(base_dir, leaf_params)

    if errors > 0:
        sys.exit(1)
    print("Metadata Verification Hub: All checks passed.")
