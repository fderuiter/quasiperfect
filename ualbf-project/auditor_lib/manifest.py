"""Proof manifest assembly, bounds validation, TCB hashing, and orchestration."""

import contextlib
import difflib
import json
import os
import re
import subprocess
import sys
from collections.abc import Collection, Sequence
from typing import Any, TextIO

import cert_util
import cli_util
import hash_util
import lean_util
from auditor_lib import resolve_auditor_attr
from auditor_lib.bindings import parse_semantic_verification_report
from auditor_lib.docs import check_documentation
from auditor_lib.env import (
    ALLOWED_AXIOMS,
    CONJECTURAL_THEOREMS,
    CORE_THEOREMS,
    GHOST_PRUNING_BINDINGS,
    _compare_manifests,
    _emit_stage,
    check_lean_environment,
    ensure_verification_lib,
    get_repo_root,
    theorem_checksum,
    walk_dir,
)
from auditor_lib.imports import check_imports
from auditor_lib.json_output import (
    _build_audit_json_payload,
    _report_manifest_failures,
)
from auditor_lib.manifest_lean import (
    FailureRecorder,
    _derive_lean_module_imports,
    _load_existing_manifest,
    _run_lean_verification_stage,
    _touch_lean_sources,
)
from verify_metadata import extract_axioms_from_lean_source


def _populate_manifest_theorems(
    manifest: dict[str, Any],
    has_lean: bool,
    theorem_statuses: dict[str, str],
    existing_statuses: dict[str, str],
    existing_entries: dict[str, dict[str, Any]],
    cwd: str,
    proof_dir: str,
    disk_proof_files: Sequence[str],
    core_theorems: Sequence[str],
    conjectural_theorems: Sequence[str],
    allowed_axioms: Collection[str],
    record_failure: FailureRecorder,
    repo_root: str | None = None,
) -> None:
    checksum_fn = resolve_auditor_attr("theorem_checksum", theorem_checksum)

    def _compute_checksum(name: str, rel_file: str, status: str) -> str:
        if checksum_fn is theorem_checksum and repo_root is not None:
            return checksum_fn(name, rel_file, status, repo_root=repo_root)
        return checksum_fn(name, rel_file, status)

    for thm in core_theorems:
        rel_file = lean_util.resolve_theorem_file(
            thm, cwd, proof_dir, disk_proof_files, "UALBF.lean"
        )
        status = (
            existing_statuses.get(thm, "unverified")
            if not has_lean
            else theorem_statuses.get(thm, "error")
        )
        checksum = _compute_checksum(thm, rel_file, status)
        entry: dict[str, Any] = {
            "name": thm,
            "file": rel_file,
            "status": status,
            "checksum": checksum,
        }
        note = existing_entries.get(thm, {}).get("note")
        if isinstance(note, str) and note.strip():
            entry["note"] = note
        manifest["theorems"].append(entry)

    for thm in conjectural_theorems:
        rel_file = lean_util.resolve_theorem_file(
            thm, cwd, proof_dir, disk_proof_files, "UALBF/Pure/ABCConjecture.lean"
        )
        status = "conjectural"
        existing_entry = existing_entries.get(thm, {})
        hyp = existing_entry.get("hypothesis_dependency", "ABCConjectureStatement")
        checksum = _compute_checksum(thm, rel_file, status)
        manifest["theorems"].append(
            {
                "name": thm,
                "file": rel_file,
                "status": status,
                "hypothesis_dependency": hyp,
                "checksum": checksum,
            }
        )

    ast_discovered_axioms = extract_axioms_from_lean_source(cwd)
    for ax in ast_discovered_axioms:
        ax_name = ax["name"]
        ax_file = ax["file"]
        existing = next(
            (
                t
                for t in manifest["theorems"]
                if t["name"] == ax_name or t["name"].split(".")[-1] == ax_name
            ),
            None,
        )
        if not existing:
            status = "axiom" if has_lean else existing_statuses.get(ax_name, "axiom")
            checksum = _compute_checksum(ax_name, ax_file, status)
            manifest["theorems"].append(
                {
                    "name": ax_name,
                    "file": ax_file,
                    "status": status,
                    "checksum": checksum,
                }
            )
            if has_lean and ax_name not in allowed_axioms:
                record_failure("unapproved_axiom_or_sorry", ax_name)


def _populate_proof_files(manifest: dict[str, Any], repo_root: str) -> None:
    proof_dir = os.path.join(repo_root, "lean4-proofs")
    proof_files = [
        {"file": rel_path, "checksum": hash_util.hash_file_bounded(full_path)}
        for full_path, rel_path in lean_util.iter_lean_proof_files(proof_dir)
    ]
    manifest["proof_files"] = sorted(proof_files, key=lambda x: x["file"])


def _sync_theorem_checksums(manifest: dict[str, Any]) -> None:
    """Sync theorem file checksums from the refreshed proof_files inventory."""
    proof_checksums = {
        entry["file"]: entry["checksum"]
        for entry in manifest.get("proof_files", [])
        if isinstance(entry, dict)
        and isinstance(entry.get("file"), str)
        and isinstance(entry.get("checksum"), str)
    }
    for theorem in manifest.get("theorems", []):
        if not isinstance(theorem, dict):
            continue
        rel_file = theorem.get("file")
        if isinstance(rel_file, str) and rel_file in proof_checksums:
            theorem["checksum"] = proof_checksums[rel_file]


def _validate_bounds_manifest(manifest: dict[str, Any], repo_root: str) -> None:
    bounds_manifest_path = os.path.join(repo_root, "bounds_manifest.json")
    if not os.path.exists(bounds_manifest_path):
        print(
            f"Warning: bounds_manifest.json not found at {bounds_manifest_path}",
            file=sys.stderr,
        )
        return

    manifest["bounds_manifest_hash"] = hash_util.hash_file_bounded(bounds_manifest_path)
    manifest_constants_lean = os.path.join(
        repo_root, "lean4-proofs", "UALBF", "ManifestConstants.lean"
    )
    if not os.path.exists(manifest_constants_lean):
        return

    with open(manifest_constants_lean, encoding="utf-8") as f:
        lean_constants_content = f.read()

    match = re.search(
        r"def TRIAL_DIVISION_LIMIT\s*:\s*Nat\s*:=\s*(\d+)",
        lean_constants_content,
    )
    if not match:
        return

    lean_trial_limit = int(match.group(1))
    trial_limit = None
    try:
        with open(bounds_manifest_path, encoding="utf-8") as f:
            bounds_json = json.load(f)
        trial_limit = (
            bounds_json.get("search_bounds", {})
            .get("trial_division_limit", {})
            .get("value")
        )
    except Exception:
        pass

    if trial_limit is None or lean_trial_limit != trial_limit:
        raise cli_util.CLIInputError(
            f"ERROR: trial_division_limit mismatch! bounds_manifest.json: {trial_limit}, ManifestConstants.lean: {lean_trial_limit}",
            hint=(
                "Synchronize search_bounds.trial_division_limit.value in bounds_manifest.json "
                "with TRIAL_DIVISION_LIMIT in lean4-proofs/UALBF/ManifestConstants.lean."
            ),
            error_code="manifest_error",
            exit_code=cli_util.EXIT_MANIFEST_ERROR,
        )


def _populate_bindings(
    manifest: dict[str, Any],
    repo_root: str,
    cwd: str,
    record_failure: FailureRecorder,
) -> None:
    ghost_map = resolve_auditor_attr("GHOST_PRUNING_BINDINGS", GHOST_PRUNING_BINDINGS)
    if (
        cert_util._has_verification_lib
        and cert_util.required_ghost_functions
        is not cert_util._missing_verification_lib
    ):
        canonical_keys = set(cert_util.required_ghost_functions())
        actual_keys = set(ghost_map.keys())
        if actual_keys != canonical_keys:
            missing = sorted(canonical_keys - actual_keys)
            extra = sorted(actual_keys - canonical_keys)
            raise cli_util.CLIInputError(
                "ERROR: GHOST_PRUNING_BINDINGS keys in auditor_lib/env.py do not match "
                "verification_lib.required_ghost_functions() "
                f"(missing={missing}, extra={extra}).",
                hint=(
                    "Synchronize GHOST_PRUNING_BINDINGS in ualbf-project/auditor_lib/env.py "
                    "with REQUIRED_GHOST_FUNCTIONS in ualbf-project/verification-lib/src/manifest.rs."
                ),
                error_code="manifest_error",
                exit_code=cli_util.EXIT_MANIFEST_ERROR,
            )
    thm_checksum_map = {t["name"]: t["checksum"] for t in manifest.get("theorems", [])}
    ghost_bindings = {}
    for fn, lean_thm in ghost_map.items():
        if lean_thm in thm_checksum_map:
            ghost_bindings[fn] = {
                "lean_theorem": lean_thm,
                "theorem_hash": thm_checksum_map[lean_thm],
            }
        else:
            print(
                f"Warning: Bound Lean theorem '{lean_thm}' for ghost function '{fn}' not found in CORE_THEOREMS.",
                file=sys.stderr,
            )
    manifest["ghost_pruning_bindings"] = ghost_bindings

    report_path = os.path.join(repo_root, "semantic_verification_report.md")
    if not os.path.exists(report_path):
        report_path = os.path.join(cwd, "semantic_verification_report.md")

    if os.path.exists(report_path):
        try:
            parse_fn = resolve_auditor_attr(
                "parse_semantic_verification_report",
                parse_semantic_verification_report,
            )
            manifest["cross_language_bindings"] = parse_fn(
                report_path, manifest, repo_root
            )
        except Exception as e:
            print(f"Error validating cross_language_bindings: {e}", file=sys.stderr)
            record_failure("cross_language_bindings", str(e))
            manifest["cross_language_bindings"] = []
    else:
        manifest["cross_language_bindings"] = []


def _run_verification_cli_hash(
    repo_root: str, cli_path: str | None, extra_args: list[str]
) -> subprocess.CompletedProcess[str]:
    result = None
    if cli_path and os.path.exists(cli_path):
        result = subprocess.run(
            [cli_path, "hash-tcb", repo_root] + extra_args,
            capture_output=True,
            text=True,
        )
    if not result or result.returncode != 0:
        result = subprocess.run(
            [
                "cargo",
                "run",
                "--release",
                "--features",
                "signing,cli",
                "--manifest-path",
                os.path.join(repo_root, "Cargo.toml"),
                "-p",
                "verification-lib",
                "--bin",
                "verification_cli",
                "--",
                "hash-tcb",
                repo_root,
            ]
            + extra_args,
            capture_output=True,
            text=True,
        )
    return result


def _find_verification_cli_path(repo_root: str) -> str | None:
    candidate_cli_paths = [
        os.path.join(repo_root, "target", "release", "verification_cli"),
        os.path.join(
            os.path.dirname(repo_root), "target", "release", "verification_cli"
        ),
        os.path.join(
            repo_root, "verification-lib", "target", "release", "verification_cli"
        ),
    ]
    return next((c for c in candidate_cli_paths if os.path.exists(c)), None)


def _populate_tcb_files(manifest: dict[str, Any], repo_root: str) -> None:
    if not os.path.exists(os.path.join(repo_root, "Cargo.toml")):
        return

    cli_path = _find_verification_cli_path(repo_root)
    result = _run_verification_cli_hash(repo_root, cli_path, ["--list-files"])
    if result.returncode != 0:
        raise RuntimeError(
            f"Failed to compute verified_logic_hash (TCB file enumeration): {result.stderr}"
        )

    raw_output = result.stdout.strip()
    if not raw_output:
        return

    try:
        parsed = json.loads(raw_output)
    except json.JSONDecodeError:
        return

    if isinstance(parsed, list) and all(
        isinstance(item, dict) and "file" in item and "checksum" in item
        for item in parsed
    ):
        manifest["tcb_files"] = sorted(parsed, key=lambda x: x["file"])


def _compute_tcb_hashes(manifest: dict[str, Any], repo_root: str) -> None:
    if not os.path.exists(os.path.join(repo_root, "Cargo.toml")):
        return

    cli_path = _find_verification_cli_path(repo_root)

    _emit_stage("Stage: Computing verified_logic_hash via verification_cli...")
    result = _run_verification_cli_hash(repo_root, cli_path, [])
    if result.returncode != 0:
        raise RuntimeError(f"Failed to compute verified_logic_hash: {result.stderr}")

    if not cli_path:
        cli_path = _find_verification_cli_path(repo_root)
    manifest["verified_logic_hash"] = result.stdout.strip()

    _emit_stage("Stage: Computing verified_extension_hash via verification_cli...")
    result_ext = _run_verification_cli_hash(repo_root, cli_path, ["--extension"])
    if result_ext.returncode != 0:
        raise RuntimeError(
            f"Failed to compute verified_extension_hash: {result_ext.stderr}"
        )
    manifest["verified_extension_hash"] = result_ext.stdout.strip()


def _normalize_lean_rel_path(path_str: str) -> str:
    normalized = path_str.replace("\\", "/").strip()
    while normalized.startswith("./"):
        normalized = normalized[2:]
    return normalized


def _resolve_targeted_file(
    raw_file: str,
    resolved_root: str,
    proof_dir: str,
    rel_to_full: dict[str, str],
    real_to_rel: dict[str, str],
) -> str:
    candidate = raw_file.strip()
    if not candidate:
        raise cli_util.CLIInputError(
            "ERROR: '--file' path must not be empty.",
            hint="Pass a .lean file path under lean4-proofs/ (e.g. 'UALBF/QPN/AbundancyBound.lean').",
            error_code="config_error",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    norm = _normalize_lean_rel_path(candidate)
    if norm in rel_to_full:
        return norm
    for prefix in ("ualbf-project/lean4-proofs/", "lean4-proofs/"):
        if norm.startswith(prefix):
            stripped = norm[len(prefix) :]
            if stripped in rel_to_full:
                return stripped

    probe_paths = [
        candidate,
        os.path.join(proof_dir, candidate),
        os.path.join(resolved_root, candidate),
    ]
    for probe in probe_paths:
        real_probe = os.path.realpath(probe)
        if real_probe in real_to_rel:
            return real_to_rel[real_probe]

    raise cli_util.CLIInputError(
        f"ERROR: Lean proof file not found under lean4-proofs/: '{raw_file}'.",
        hint=(
            "Pass a valid .lean file path under lean4-proofs/ "
            "(e.g. 'UALBF/QPN/AbundancyBound.lean')."
        ),
        error_code="config_error",
        exit_code=cli_util.EXIT_CONFIG_ERROR,
    )


def _resolve_targeted_theorem(raw_name: str, core_theorems: Sequence[str]) -> str:
    candidate = raw_name.strip()
    if not candidate:
        raise cli_util.CLIInputError(
            "ERROR: '--theorem' name must not be empty.",
            hint="Pass a fully qualified or unambiguous short theorem name from CORE_THEOREMS.",
            error_code="config_error",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    if candidate in core_theorems:
        return candidate

    short_matches = [thm for thm in core_theorems if thm.split(".")[-1] == candidate]
    if len(short_matches) == 1:
        return short_matches[0]
    if len(short_matches) > 1:
        options = ", ".join(short_matches[:5])
        if len(short_matches) > 5:
            options += f", ... (+{len(short_matches) - 5} more)"
        raise cli_util.CLIInputError(
            f"ERROR: Ambiguous short theorem name '{candidate}' matches multiple CORE_THEOREMS: {options}.",
            hint="Specify the exact fully qualified theorem name (e.g. 'UALBF.Engine.ruleA_safe').",
            error_code="config_error",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    short_names = [thm.split(".")[-1] for thm in core_theorems]
    close_fqn = difflib.get_close_matches(
        candidate, list(core_theorems), n=3, cutoff=0.6
    )
    close_short = difflib.get_close_matches(candidate, short_names, n=3, cutoff=0.6)
    suggestions = list(dict.fromkeys(close_fqn + close_short))[:3]
    hint = (
        f"Did you mean: {', '.join(suggestions)}?"
        if suggestions
        else "Check CORE_THEOREMS in cert_lib/schema.py for valid theorem names."
    )
    raise cli_util.CLIInputError(
        f"ERROR: Unknown theorem '{candidate}' (not found in CORE_THEOREMS).",
        hint=hint,
        error_code="config_error",
        exit_code=cli_util.EXIT_CONFIG_ERROR,
    )


def _resolve_targeted_selection(
    theorems: Sequence[str],
    files: Sequence[str],
    *,
    resolved_root: str,
    cwd: str,
    proof_dir: str,
    core_theorems: Sequence[str],
) -> tuple[list[str], list[str]]:
    file_entries = [
        (full_path, _normalize_lean_rel_path(rel_path))
        for full_path, rel_path in lean_util.iter_lean_proof_files(proof_dir)
    ]
    disk_proof_files = [rel_path for _, rel_path in file_entries]
    rel_to_full = {rel_path: full_path for full_path, rel_path in file_entries}
    real_to_rel = {
        os.path.realpath(full_path): rel_path for full_path, rel_path in file_entries
    }

    theorem_to_file_cache: dict[str, str] = {}

    def _file_for_theorem(thm: str) -> str:
        if thm not in theorem_to_file_cache:
            resolved = lean_util.resolve_theorem_file(
                thm, cwd, proof_dir, disk_proof_files, "UALBF.lean"
            )
            theorem_to_file_cache[thm] = _normalize_lean_rel_path(resolved)
        return theorem_to_file_cache[thm]

    selected_theorems: list[str] = []
    seen_theorems: set[str] = set()
    selected_files: list[str] = []
    seen_files: set[str] = set()

    for raw_file in files:
        rel_file = _resolve_targeted_file(
            raw_file, resolved_root, proof_dir, rel_to_full, real_to_rel
        )
        if rel_file not in seen_files:
            seen_files.add(rel_file)
            selected_files.append(rel_file)

        matched_in_file = [
            thm for thm in core_theorems if _file_for_theorem(thm) == rel_file
        ]
        if not matched_in_file:
            raise cli_util.CLIInputError(
                f"ERROR: No CORE_THEOREMS declarations found in '{rel_file}'.",
                hint=(
                    "Pass a Lean file containing audited CORE_THEOREMS or specify "
                    "'--theorem <NAME>'."
                ),
                error_code="config_error",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        for thm in matched_in_file:
            if thm not in seen_theorems:
                seen_theorems.add(thm)
                selected_theorems.append(thm)

    for raw_thm in theorems:
        resolved_thm = _resolve_targeted_theorem(raw_thm, core_theorems)
        if resolved_thm not in seen_theorems:
            seen_theorems.add(resolved_thm)
            selected_theorems.append(resolved_thm)
        rel_file = _file_for_theorem(resolved_thm)
        if rel_file not in seen_files:
            seen_files.add(rel_file)
            selected_files.append(rel_file)

    return selected_theorems, selected_files


def _run_targeted_audit(
    *,
    theorems: Sequence[str],
    files: Sequence[str],
    json_mode: bool = False,
    json_out: TextIO | None = None,
    repo_root: str | None = None,
) -> None:
    failure_categories: dict[str, list[str]] = {}

    def record_failure(category: str, detail: str | None = None) -> None:
        details = failure_categories.setdefault(category, [])
        if detail and detail not in details:
            details.append(detail)

    if repo_root is not None:
        resolved_root = os.path.abspath(repo_root)
        cwd = os.path.join(resolved_root, "lean4-proofs")
    else:
        resolved_root = str(resolve_auditor_attr("get_repo_root", get_repo_root)())
        cwd = (
            "lean4-proofs"
            if os.path.exists("lean4-proofs")
            else os.path.join(resolved_root, "lean4-proofs")
        )
    proof_dir = os.path.join(resolved_root, "lean4-proofs")

    core_theorems = resolve_auditor_attr("CORE_THEOREMS", CORE_THEOREMS)
    allowed_axioms = resolve_auditor_attr("ALLOWED_AXIOMS", ALLOWED_AXIOMS)

    selected_theorems, selected_files = _resolve_targeted_selection(
        theorems,
        files,
        resolved_root=resolved_root,
        cwd=cwd,
        proof_dir=proof_dir,
        core_theorems=core_theorems,
    )

    has_lean = resolve_auditor_attr("check_lean_environment", check_lean_environment)()
    if not has_lean:
        record_failure("missing_lean")
        _report_manifest_failures(
            failure_categories,
            check_mode=False,
            manifest={"theorems": []},
            json_mode=json_mode,
            json_out=json_out,
            targeted_mode=True,
            selected_theorems=selected_theorems,
            selected_files=selected_files,
        )

    module_imports = _derive_lean_module_imports(selected_files)
    _emit_stage(
        f"Stage: Running read-only targeted audit for {len(selected_theorems)} theorem(s) "
        f"across {len(selected_files)} file(s) (imports: {', '.join(module_imports)})..."
    )

    theorem_statuses = _run_lean_verification_stage(
        cwd,
        0.0,
        selected_theorems,
        allowed_axioms,
        record_failure,
        repo_root=resolved_root,
        module_imports=module_imports,
        targeted=True,
    )

    if not json_mode:
        failed_entries = failure_categories.get(
            "unapproved_axiom_or_sorry", []
        ) + failure_categories.get("lean_resolution", [])
        for thm in selected_theorems:
            status = theorem_statuses.get(thm, "error")
            is_failed = any(
                entry == thm or entry.startswith(f"{thm} (") for entry in failed_entries
            )
            is_ok = status in ("proven", "axiom") and not is_failed
            label = "PASS" if is_ok else "FAIL"
            print(f"{label} {thm} ({status})")

    if failure_categories:
        _report_manifest_failures(
            failure_categories,
            check_mode=False,
            manifest={"theorems": []},
            json_mode=json_mode,
            json_out=json_out,
            targeted_mode=True,
            selected_theorems=selected_theorems,
            selected_files=selected_files,
        )

    if json_mode:
        payload = _build_audit_json_payload(
            check_mode=False,
            exit_code=cli_util.EXIT_SUCCESS,
            theorem_count=len(selected_theorems),
            verified_logic_hash=None,
            verified_extension_hash=None,
            failure_categories={},
            targeted_mode=True,
            selected_theorems=selected_theorems,
            selected_files=selected_files,
        )
        cli_util.emit_json_result(payload, stream=json_out)
    else:
        print(
            f"Targeted audit passed: {len(selected_theorems)} theorem(s) verified "
            "(read-only; proof_manifest.json unchanged)."
        )


def _generate_manifest_impl(
    check_mode: bool = False,
    host_manifest_path: str | None = None,
    commit_state: dict[str, Any] | None = None,
    json_mode: bool = False,
    repo_root: str | None = None,
    theorems: Sequence[str] | None = None,
    files: Sequence[str] | None = None,
) -> None:
    json_out = sys.stdout
    stdout_ctx = (
        contextlib.redirect_stdout(sys.stderr)
        if json_mode
        else contextlib.nullcontext()
    )
    with stdout_ctx:
        if theorems or files:
            return _run_targeted_audit(
                theorems=list(theorems or []),
                files=list(files or []),
                json_mode=json_mode,
                json_out=json_out,
                repo_root=repo_root,
            )
        return _generate_manifest_body(
            check_mode=check_mode,
            host_manifest_path=host_manifest_path,
            commit_state=commit_state,
            json_mode=json_mode,
            json_out=json_out,
            repo_root=repo_root,
        )


_ROOT_UALBF_IMPORT_RE = re.compile(
    r"^\s*import\s+(UALBF(?:\.[A-Za-z0-9_']+)+)\b", re.MULTILINE
)


def _extract_root_ualbf_imports(proof_dir: str) -> list[str]:
    """Extract relative .lean file paths for all `import UALBF.*` modules in UALBF.lean."""
    root_lean_path = os.path.join(proof_dir, "UALBF.lean")
    if not os.path.exists(root_lean_path):
        return []
    with open(root_lean_path, encoding="utf-8") as f:
        content = f.read()
    modules: list[str] = []
    seen: set[str] = set()
    for match in _ROOT_UALBF_IMPORT_RE.finditer(content):
        rel_path = match.group(1).replace(".", "/") + ".lean"
        if rel_path not in seen:
            seen.add(rel_path)
            modules.append(rel_path)
    return modules


def _check_root_imports_parity(
    proof_dir: str,
    existing_registered_files: set[str],
    old_manifest: dict[str, Any],
    *,
    check_mode: bool = False,
    json_mode: bool = False,
    json_out: TextIO | None = None,
) -> None:
    """Verify every module imported in lean4-proofs/UALBF.lean is registered in proof_manifest.json."""
    if not (existing_registered_files and old_manifest.get("proof_files")):
        return
    imported_files = _extract_root_ualbf_imports(proof_dir)
    if not imported_files:
        return
    normalized_registered = {
        _normalize_lean_rel_path(path) for path in existing_registered_files
    }
    missing = [
        rel_path
        for rel_path in imported_files
        if _normalize_lean_rel_path(rel_path) not in normalized_registered
    ]
    if not missing:
        return
    for rel_path in missing:
        print(
            f"ERROR: Lean module imported in UALBF.lean is missing from proof_manifest.json: {rel_path}",
            file=sys.stderr,
        )
    if json_mode:
        payload = _build_audit_json_payload(
            check_mode=check_mode,
            exit_code=cli_util.EXIT_MANIFEST_ERROR,
            theorem_count=None,
            verified_logic_hash=None,
            verified_extension_hash=None,
            failure_categories={"unmanifested_root_import": list(missing)},
        )
        cli_util.emit_json_result(payload, stream=json_out)
        sys.exit(cli_util.EXIT_MANIFEST_ERROR)
    sys.exit(1)


def _check_unmanifested_proof_files(
    existing_registered_files: set[str],
    old_manifest: dict[str, Any],
    disk_proof_files: Sequence[str],
    *,
    check_mode: bool = False,
    json_mode: bool = False,
    json_out: TextIO | None = None,
) -> None:
    if not (existing_registered_files and old_manifest.get("proof_files")):
        return
    unmanifested = [
        df for df in disk_proof_files if df not in existing_registered_files
    ]
    if not unmanifested:
        return
    for df in unmanifested:
        print(
            f"ERROR: Unmanifested proof source file found on disk: {df}",
            file=sys.stderr,
        )
    if json_mode:
        payload = _build_audit_json_payload(
            check_mode=check_mode,
            exit_code=cli_util.EXIT_MANIFEST_ERROR,
            theorem_count=None,
            verified_logic_hash=None,
            verified_extension_hash=None,
            failure_categories={"unmanifested_proof_file": list(unmanifested)},
        )
        cli_util.emit_json_result(payload, stream=json_out)
        sys.exit(cli_util.EXIT_MANIFEST_ERROR)
    sys.exit(1)


def _generate_manifest_body(
    check_mode: bool = False,
    host_manifest_path: str | None = None,
    commit_state: dict[str, Any] | None = None,
    json_mode: bool = False,
    json_out: TextIO | None = None,
    repo_root: str | None = None,
) -> None:
    failure_categories: dict[str, list[str]] = {}

    def record_failure(category: str, detail: str | None = None) -> None:
        details = failure_categories.setdefault(category, [])
        if detail and detail not in details:
            details.append(detail)

    has_lean = resolve_auditor_attr("check_lean_environment", check_lean_environment)()
    if not has_lean:
        record_failure("missing_lean")
    manifest: dict[str, Any] = {"theorems": []}

    explicit_repo_root = repo_root is not None
    if repo_root is not None:
        resolved_root = os.path.abspath(repo_root)
    else:
        resolved_root = resolve_auditor_attr("get_repo_root", get_repo_root)()
    cwd = (
        "lean4-proofs"
        if not explicit_repo_root and os.path.exists("lean4-proofs")
        else os.path.join(resolved_root, "lean4-proofs")
    )
    manifest_path = os.path.join(resolved_root, "proof_manifest.json")

    (
        old_manifest,
        existing_statuses,
        existing_entries,
        existing_manifest_status,
        existing_registered_files,
    ) = _load_existing_manifest(manifest_path)

    proof_dir = os.path.join(resolved_root, "lean4-proofs")
    disk_proof_files = [
        rel_path for _, rel_path in lean_util.iter_lean_proof_files(proof_dir)
    ]

    _check_root_imports_parity(
        proof_dir,
        existing_registered_files,
        old_manifest,
        check_mode=check_mode,
        json_mode=json_mode,
        json_out=json_out,
    )

    _check_unmanifested_proof_files(
        existing_registered_files,
        old_manifest,
        disk_proof_files,
        check_mode=check_mode,
        json_mode=json_mode,
        json_out=json_out,
    )

    if not has_lean:
        if existing_manifest_status is not None:
            manifest["status"] = existing_manifest_status
        elif not existing_statuses:
            manifest["status"] = "unverified"

    past = 0.0
    if has_lean:
        past = lean_util.get_lake_artifact_past_mtime(cwd, walk_dir)
        _touch_lean_sources(cwd, past)

    ensure_fn = resolve_auditor_attr("ensure_verification_lib", ensure_verification_lib)
    if ensure_fn is ensure_verification_lib:
        ensure_fn(repo_root=resolved_root)
    else:
        ensure_fn()

    core_theorems = resolve_auditor_attr("CORE_THEOREMS", CORE_THEOREMS)
    conjectural_theorems = resolve_auditor_attr(
        "CONJECTURAL_THEOREMS", CONJECTURAL_THEOREMS
    )
    allowed_axioms = resolve_auditor_attr("ALLOWED_AXIOMS", ALLOWED_AXIOMS)

    theorem_statuses = (
        _run_lean_verification_stage(
            cwd,
            past,
            core_theorems,
            allowed_axioms,
            record_failure,
            repo_root=resolved_root,
        )
        if has_lean
        else {}
    )

    _populate_manifest_theorems(
        manifest,
        has_lean,
        theorem_statuses,
        existing_statuses,
        existing_entries,
        cwd,
        proof_dir,
        disk_proof_files,
        core_theorems,
        conjectural_theorems,
        allowed_axioms,
        record_failure,
        repo_root=resolved_root,
    )

    _populate_proof_files(manifest, resolved_root)

    _validate_bounds_manifest(manifest, resolved_root)
    _populate_bindings(manifest, resolved_root, cwd, record_failure)

    if not explicit_repo_root:
        resolved_root = resolve_auditor_attr("get_repo_root", get_repo_root)()
    _populate_tcb_files(manifest, resolved_root)

    manifest["verified_logic_hash"] = "0" * 64
    manifest["verified_extension_hash"] = "0" * 64
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")

    _compute_tcb_hashes(manifest, resolved_root)

    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")

    if commit_state is not None:
        commit_state["finalized"] = True

    if not resolve_auditor_attr("check_documentation", check_documentation)(
        manifest, repo_root=resolved_root
    ):
        record_failure("documentation")

    if not resolve_auditor_attr("check_imports", check_imports)(resolved_root):
        record_failure("imports")

    if check_mode and host_manifest_path is not None:
        compare_fn = resolve_auditor_attr("_compare_manifests", _compare_manifests)
        if not compare_fn(host_manifest_path, manifest_path):
            record_failure("manifest_drift")

    if failure_categories:
        _report_manifest_failures(
            failure_categories,
            check_mode=check_mode,
            manifest=manifest,
            json_mode=json_mode,
            json_out=json_out,
        )

    if json_mode:
        payload = _build_audit_json_payload(
            check_mode=check_mode,
            exit_code=cli_util.EXIT_SUCCESS,
            theorem_count=len(manifest.get("theorems", [])),
            verified_logic_hash=manifest.get("verified_logic_hash"),
            verified_extension_hash=manifest.get("verified_extension_hash"),
            failure_categories={},
        )
        cli_util.emit_json_result(payload, stream=json_out)
    elif check_mode:
        print("Proof manifest check passed: proof_manifest.json is up to date.")
    else:
        print("Proof manifest generated at proof_manifest.json")
