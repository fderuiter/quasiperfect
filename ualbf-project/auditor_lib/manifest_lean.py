"""Lean 4 build, environment setup, and axiom extraction helpers for manifest generation."""

import contextlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Collection, Sequence
from typing import Any, Protocol

import env_util
from auditor_lib import resolve_auditor_attr
from auditor_lib.env import (
    _emit_stage,
    fetch_proofwidgets_assets,
    get_repo_root,
    offline_lake_manifest,
    walk_dir,
)

LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS = 120


class FailureRecorder(Protocol):
    def __call__(self, category: str, detail: str | None = None) -> None: ...


def _load_existing_manifest(
    manifest_path: str,
) -> tuple[
    dict[str, Any],
    dict[str, str],
    dict[str, dict[str, Any]],
    str | None,
    set[str],
]:
    old_manifest = {}
    existing_statuses = {}
    existing_entries = {}
    existing_manifest_status = None
    existing_registered_files = set()
    if os.path.exists(manifest_path):
        try:
            with open(manifest_path, encoding="utf-8") as f:
                old_manifest = json.load(f)
                existing_manifest_status = old_manifest.get("status")
                for thm in old_manifest.get("theorems", []):
                    existing_statuses[thm["name"]] = thm["status"]
                    existing_entries[thm["name"]] = thm
                    if "file" in thm:
                        existing_registered_files.add(thm["file"])
                        if thm["file"].startswith("lean4-proofs/"):
                            existing_registered_files.add(
                                thm["file"][len("lean4-proofs/") :]
                            )
                for pf in old_manifest.get("proof_files", []):
                    if "file" in pf:
                        existing_registered_files.add(pf["file"])
                        if pf["file"].startswith("lean4-proofs/"):
                            existing_registered_files.add(
                                pf["file"][len("lean4-proofs/") :]
                            )
        except Exception:
            pass
    return (
        old_manifest,
        existing_statuses,
        existing_entries,
        existing_manifest_status,
        existing_registered_files,
    )


def _touch_lean_sources(cwd: str, past: float) -> None:
    if not os.path.exists(cwd):
        return
    for root, dirs, files in os.walk(cwd):
        dirs[:] = [d for d in dirs if d != ".lake" and d != "build"]
        for name in dirs + files:
            try:
                p = os.path.join(root, name)
                if os.path.islink(p):
                    continue
                try:
                    st = os.stat(p)
                    os.chmod(p, st.st_mode | 0o200)
                except Exception:
                    pass
                os.utime(p, (past, past))
            except Exception:
                pass


def _build_lean_if_needed(
    cwd: str,
    env: dict[str, str],
    record_failure: FailureRecorder,
    repo_root: str | None = None,
) -> None:
    fetch_fn = resolve_auditor_attr(
        "fetch_proofwidgets_assets", fetch_proofwidgets_assets
    )
    if fetch_fn is fetch_proofwidgets_assets and repo_root is not None:
        fetch_fn(cwd, env, repo_root=repo_root)
    else:
        fetch_fn(cwd, env)

    is_gha = os.environ.get("GITHUB_ACTIONS") == "true"
    lake_build_dir = os.path.join(cwd, ".lake", "build")
    if (
        not is_gha
        and not os.path.exists(lake_build_dir)
        and shutil.which("lake") is not None
    ):
        _emit_stage("Stage: Fetching Mathlib cache via lake exe cache get...")
        subprocess.run(["lake", "exe", "cache", "get"], cwd=cwd, env=env, check=False)
        _emit_stage("Stage: Building ProofWidgets via lake build proofwidgets...")
        subprocess.run(["lake", "build", "proofwidgets"], cwd=cwd, env=env, check=False)
        _emit_stage("Stage: Building Lean 4 proofs via lake build UALBF...")
        build_res = subprocess.run(
            ["lake", "build", "UALBF"], cwd=cwd, env=env, check=False
        )
        if build_res.returncode != 0:
            print("Error: Lean compilation failed during build.", file=sys.stderr)
            record_failure("lean_build", "lake build UALBF returned non-zero")


def _build_lean_env_and_dynlibs(
    cwd: str,
    env: dict[str, str],
    lean_sysroot: str | None,
    repo_root: str | None = None,
) -> list[str]:
    lean_path_dirs = [
        os.path.abspath(os.path.join(cwd, ".lake", "build", "lib", "lean")),
        os.path.abspath(os.path.join(cwd, ".lake", "build", "lib")),
    ]
    pkgs_dir = os.path.abspath(os.path.join(cwd, ".lake", "packages"))
    if os.path.exists(pkgs_dir):
        for pkg in os.listdir(pkgs_dir):
            pkg_dir = os.path.join(pkgs_dir, pkg)
            if not os.path.isdir(pkg_dir):
                continue
            for sub in [
                os.path.join(pkg_dir, ".lake", "build", "lib", "lean"),
                os.path.join(pkg_dir, ".lake", "build", "lib"),
                os.path.join(pkg_dir, "build", "lib", "lean"),
                os.path.join(pkg_dir, "build", "lib"),
                os.path.join(pkg_dir, "lib", "lean"),
                os.path.join(pkg_dir, "lib"),
            ]:
                if os.path.exists(sub) and sub not in lean_path_dirs:
                    lean_path_dirs.append(sub)

    lake_dir = os.path.abspath(os.path.join(cwd, ".lake"))
    if os.path.exists(lake_dir):
        for root, _dirs, _files in walk_dir(lake_dir):
            if os.path.basename(root) in ("lib", "lean") and root not in lean_path_dirs:
                lean_path_dirs.append(root)

    if not lean_sysroot:
        try:
            res_sys = subprocess.run(
                ["lean", "--print-prefix"], capture_output=True, text=True
            )
            if res_sys.returncode == 0 and res_sys.stdout.strip():
                lean_sysroot = res_sys.stdout.strip()
        except Exception:
            pass

    if lean_sysroot:
        env["LEAN_SYSROOT"] = lean_sysroot
        env["PATH"] = f"{os.path.join(lean_sysroot, 'bin')}:{env.get('PATH', '')}"
        for sys_sub in [
            os.path.join(lean_sysroot, "lib", "lean"),
            os.path.join(lean_sysroot, "lib"),
        ]:
            if os.path.exists(sys_sub) and sys_sub not in lean_path_dirs:
                lean_path_dirs.append(sys_sub)

    if "LEAN_PATH" in env and env["LEAN_PATH"]:
        for entry in env["LEAN_PATH"].split(":"):
            if entry and entry not in lean_path_dirs:
                lean_path_dirs.append(entry)
    env["LEAN_PATH"] = ":".join(lean_path_dirs)

    resolved_root = (
        os.path.abspath(repo_root)
        if repo_root is not None
        else resolve_auditor_attr("get_repo_root", get_repo_root)()
    )
    cur_root = os.getcwd()
    cwd_parent = os.path.dirname(os.path.abspath(cwd))
    dynlib_scan_dirs = []
    for pr in [cur_root, resolved_root, cwd_parent]:
        for sub in [
            os.path.join(pr, "target", "release"),
            os.path.join(pr, "verification-lib", "target", "release"),
            os.path.join(pr, "lean4-proofs", "target", "release"),
            os.path.join(pr, "lean4-proofs", ".lake", "build", "lib"),
            os.path.join(cwd, "target", "release"),
            os.path.join(cwd, "verification-lib", "target", "release"),
            os.path.join(cwd, ".lake", "build", "lib"),
        ]:
            abs_sub = os.path.abspath(sub)
            if abs_sub not in dynlib_scan_dirs:
                dynlib_scan_dirs.append(abs_sub)

    ld_paths = (
        list(dynlib_scan_dirs)
        + [os.path.abspath(os.path.join(cwd, ".lake", "build", "lib"))]
        + [d for d in lean_path_dirs if d not in dynlib_scan_dirs]
    )
    if "LD_LIBRARY_PATH" in env and env["LD_LIBRARY_PATH"]:
        for entry in env["LD_LIBRARY_PATH"].split(":"):
            if entry and entry not in ld_paths:
                ld_paths.append(entry)
    env["LD_LIBRARY_PATH"] = ":".join(ld_paths)

    env["LAKE_OFFLINE"] = "1"
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_CONFIG_NOSYSTEM"] = "1"

    dynlib_args = []
    for d in dynlib_scan_dirs:
        if os.path.exists(d):
            try:
                for f in os.listdir(d):
                    if (
                        f.startswith("libverification_lib")
                        or f.startswith("verification_lib")
                    ) and f.endswith((".so", ".dylib", ".dll")):
                        full_so = os.path.join(d, f)
                        if full_so not in dynlib_args:
                            dynlib_args.extend(["--load-dynlib", full_so])
            except Exception:
                pass
    return dynlib_args


def _derive_lean_module_imports(rel_files: Sequence[str]) -> list[str]:
    """Derive deduplicated dotted Lean 4 module names from relative .lean file paths."""
    imports: list[str] = []
    seen: set[str] = set()
    for rel_file in rel_files:
        normalized = rel_file.replace("\\", "/").strip()
        while normalized.startswith("./"):
            normalized = normalized[2:]
        if normalized.startswith("lean4-proofs/"):
            normalized = normalized[len("lean4-proofs/") :]
        if normalized.endswith(".lean"):
            normalized = normalized[: -len(".lean")]
        module_name = normalized.replace("/", ".").strip(".")
        if module_name and module_name not in seen:
            seen.add(module_name)
            imports.append(module_name)
    return imports or ["UALBF"]


def _run_lean_axiom_extraction(
    cwd: str,
    env: dict[str, str],
    lean_file: str,
    lean_path: str,
    dynlib_args: list[str],
    record_failure: FailureRecorder,
    *,
    read_only: bool = False,
) -> tuple[subprocess.CompletedProcess[str], str, bool]:
    result = None
    output = ""
    lean_timed_out = False
    lake_ctx = contextlib.nullcontext() if read_only else offline_lake_manifest(cwd)
    with lake_ctx:
        if os.path.exists(lean_path):
            _emit_stage("Stage: Extracting Lean 4 theorem axioms via lean...")
            try:
                if dynlib_args:
                    res_direct = subprocess.run(
                        ["lean"] + dynlib_args + [lean_file],
                        cwd=cwd,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS,
                    )
                    if res_direct.returncode == 0:
                        result = res_direct
                        output = res_direct.stdout + res_direct.stderr

                if result is None:
                    res_direct = subprocess.run(
                        ["lean", lean_file],
                        cwd=cwd,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS,
                    )
                    if res_direct.returncode == 0:
                        result = res_direct
                        output = res_direct.stdout + res_direct.stderr
            except Exception:
                pass

        if result is None:
            _emit_stage("Stage: Extracting Lean 4 theorem axioms via lake env lean...")
            try:
                result = subprocess.run(
                    ["lake", "env", "lean", lean_file],
                    cwd=cwd,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS,
                )
            except subprocess.TimeoutExpired:
                print(
                    f"Error: 'lake env lean' timed out after {LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS} seconds during axiom extraction.",
                    file=sys.stderr,
                )
                lean_timed_out = True
                record_failure(
                    "lean_timeout",
                    f"'lake env lean' timed out after {LEAN_AXIOM_EXTRACTION_TIMEOUT_SECS} seconds",
                )
                result = subprocess.CompletedProcess(
                    args=["lake", "env", "lean", lean_file],
                    returncode=1,
                    stdout="",
                    stderr="Error: Lean axiom extraction timed out.",
                )
            output = result.stdout + result.stderr

    return result, output, lean_timed_out


def _parse_lean_axiom_output(
    output: str,
    result: subprocess.CompletedProcess[str],
    lean_timed_out: bool,
    core_theorems: Sequence[str],
    allowed_axioms: Collection[str],
    record_failure: FailureRecorder,
) -> dict[str, str]:
    theorem_statuses = {}
    has_any_thm_matched = any(
        f"'{thm}' depends on axioms:" in output
        or f"{thm}' depends on axioms:" in output
        or f"{thm} depends on axioms:" in output
        or f"'{thm.split('.')[-1]}' depends on axioms:" in output
        or f"{thm.split('.')[-1]}' depends on axioms:" in output
        or f"{thm.split('.')[-1]} depends on axioms:" in output
        for thm in core_theorems
    )

    for thm in core_theorems:
        short_thm = thm.split(".")[-1]
        has_thm_in_output = (
            f"'{thm}' depends on axioms:" in output
            or f"{thm}' depends on axioms:" in output
            or f"{thm} depends on axioms:" in output
            or f"'{short_thm}' depends on axioms:" in output
            or f"{short_thm}' depends on axioms:" in output
            or f"{short_thm} depends on axioms:" in output
        )
        if result.returncode != 0 and not has_thm_in_output:
            theorem_statuses[thm] = "error"
            if not lean_timed_out:
                record_failure("lean_resolution", thm)
                print(f"Error resolving {thm}: {result.stderr}", file=sys.stderr)
            continue

        idx = output.find(f"'{thm}' depends on axioms:")
        if idx == -1:
            idx = output.find(f"{thm}' depends on axioms:")
        if idx == -1:
            idx = output.find(f"{thm} depends on axioms:")
        if idx == -1:
            idx = output.find(f"'{short_thm}' depends on axioms:")
        if idx == -1:
            idx = output.find(f"{short_thm}' depends on axioms:")
        if idx == -1:
            idx = output.find(f"{short_thm} depends on axioms:")
        if idx == -1 and not has_any_thm_matched and "depends on axioms:" in output:
            idx = output.find("depends on axioms:")

        if idx == -1:
            theorem_statuses[thm] = "error"
            if not lean_timed_out:
                record_failure("lean_resolution", thm)
            if (
                f"unknown identifier '{thm}'" in output
                or "error: " in output
                or result.returncode != 0
            ):
                print(
                    f"Error resolving {thm}: unknown identifier or error",
                    file=sys.stderr,
                )
            else:
                print(
                    f"Error resolving {thm}: missing theorem header in Lean output",
                    file=sys.stderr,
                )
        else:
            start_bracket = output.find("[", idx)
            end_bracket = output.find("]", start_bracket)
            if start_bracket != -1 and end_bracket != -1:
                ax_str = output[start_bracket + 1 : end_bracket]
                ax_str = ax_str.replace("\n", "").replace(" ", "")
                axioms = [a.strip() for a in ax_str.split(",") if a.strip()]

                status = "proven"
                for ax in axioms:
                    if ax == "sorryAx":
                        status = "sorry"
                        record_failure("unapproved_axiom_or_sorry", f"{thm} (sorryAx)")
                        break
                    elif ax not in ["propext", "Classical.choice", "Quot.sound"]:
                        status = "axiom"
                        if thm not in allowed_axioms and ax not in allowed_axioms:
                            record_failure("unapproved_axiom_or_sorry", f"{thm} ({ax})")
                        break
                theorem_statuses[thm] = status
            else:
                theorem_statuses[thm] = "error"
                if not lean_timed_out:
                    record_failure("lean_resolution", thm)

    return theorem_statuses


def _run_lean_verification_stage(
    cwd: str,
    past: float,
    core_theorems: Sequence[str],
    allowed_axioms: Collection[str],
    record_failure: FailureRecorder,
    repo_root: str | None = None,
    *,
    module_imports: Sequence[str] | None = None,
    targeted: bool = False,
) -> dict[str, str]:
    env = os.environ.copy()
    lean_sysroot = env_util.get_env_var("LEAN_SYSROOT")
    if lean_sysroot:
        env["LEAN_SYSROOT"] = lean_sysroot
        env["PATH"] = f"{os.path.join(lean_sysroot, 'bin')}:{env.get('PATH', '')}"

    if not targeted:
        _build_lean_if_needed(cwd, env, record_failure, repo_root=repo_root)

    imports = list(module_imports) if module_imports else ["UALBF"]

    if targeted:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            prefix="ualbf_targeted_axioms_",
            suffix=".lean",
            dir=tempfile.gettempdir(),
            delete=False,
        ) as f:
            for mod_name in imports:
                f.write(f"import {mod_name}\n")
            for thm in core_theorems:
                f.write(f"#print axioms {thm}\n")
            lean_path = f.name
        lean_file = lean_path
    else:
        lean_file = "find_axioms.lean"
        lean_path = os.path.join(cwd, lean_file)
        os.makedirs(os.path.dirname(os.path.abspath(lean_path)), exist_ok=True)
        with open(lean_path, "w", encoding="utf-8") as f:
            for mod_name in imports:
                f.write(f"import {mod_name}\n")
            for thm in core_theorems:
                f.write(f"#print axioms {thm}\n")
        with contextlib.suppress(Exception):
            os.utime(lean_path, (past, past))

    dynlib_args = _build_lean_env_and_dynlibs(
        cwd, env, lean_sysroot, repo_root=repo_root
    )
    try:
        result, output, lean_timed_out = _run_lean_axiom_extraction(
            cwd,
            env,
            lean_file,
            lean_path,
            dynlib_args,
            record_failure,
            read_only=targeted,
        )
    finally:
        if os.path.exists(lean_path):
            with contextlib.suppress(OSError):
                os.remove(lean_path)

    return _parse_lean_axiom_output(
        output, result, lean_timed_out, core_theorems, allowed_axioms, record_failure
    )
