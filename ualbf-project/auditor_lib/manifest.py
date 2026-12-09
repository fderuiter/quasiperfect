"""Proof manifest assembly, bounds validation, TCB hashing, and orchestration."""

import contextlib
import json
import os
import re
import subprocess
import sys
from typing import Any

import cli_util
import hash_util
import lean_util
from verify_metadata import extract_axioms_from_lean_source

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
    _load_existing_manifest,
    _run_lean_verification_stage,
    _touch_lean_sources,
)


def _populate_manifest_theorems(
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
    repo_root=None,
):
    checksum_fn = resolve_auditor_attr("theorem_checksum", theorem_checksum)

    def _compute_checksum(name, rel_file, status):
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
        manifest["theorems"].append(
            {"name": thm, "file": rel_file, "status": status, "checksum": checksum}
        )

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


def _validate_bounds_manifest(manifest, repo_root):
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


def _populate_bindings(manifest, repo_root, cwd, record_failure):
    ghost_map = resolve_auditor_attr("GHOST_PRUNING_BINDINGS", GHOST_PRUNING_BINDINGS)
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


def _run_verification_cli_hash(repo_root, cli_path, extra_args):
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


def _find_verification_cli_path(repo_root):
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


def _populate_tcb_files(manifest, repo_root):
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


def _compute_tcb_hashes(manifest, repo_root):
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


def _generate_manifest_impl(
    check_mode=False,
    host_manifest_path=None,
    commit_state=None,
    json_mode=False,
    repo_root=None,
):
    json_out = sys.stdout
    stdout_ctx = (
        contextlib.redirect_stdout(sys.stderr)
        if json_mode
        else contextlib.nullcontext()
    )
    with stdout_ctx:
        return _generate_manifest_body(
            check_mode=check_mode,
            host_manifest_path=host_manifest_path,
            commit_state=commit_state,
            json_mode=json_mode,
            json_out=json_out,
            repo_root=repo_root,
        )


def _check_unmanifested_proof_files(
    existing_registered_files,
    old_manifest,
    disk_proof_files,
    *,
    check_mode=False,
    json_mode=False,
    json_out=None,
):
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
    check_mode=False,
    host_manifest_path=None,
    commit_state=None,
    json_mode=False,
    json_out=None,
    repo_root=None,
):
    failure_categories: dict[str, list[str]] = {}

    def record_failure(category, detail=None):
        details = failure_categories.setdefault(category, [])
        if detail and detail not in details:
            details.append(detail)

    has_lean = resolve_auditor_attr("check_lean_environment", check_lean_environment)()
    if not has_lean:
        record_failure("missing_lean")
    manifest: dict[str, Any] = {"theorems": []}

    explicit_repo_root = repo_root is not None
    if explicit_repo_root:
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

    proof_files = [
        {"file": rel_path, "checksum": hash_util.hash_file_bounded(full_path)}
        for full_path, rel_path in lean_util.iter_lean_proof_files(proof_dir)
    ]
    manifest["proof_files"] = sorted(proof_files, key=lambda x: x["file"])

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
