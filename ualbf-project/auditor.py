#!/usr/bin/env python3
import argparse
import ast
import cli_util
import contextlib
import difflib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import uuid
import hash_util
import cert_util
import env_util
import lean_util
from verify_metadata import (
    extract_fqns_from_lean_content,
    extract_axioms_from_lean_source,
    strip_comments,
    SAFE_COMMON_WORDS,
)


def get_repo_root():
    if (
        env_util.get_env_var("UALBF_IN_STAGING_WORKSPACE")
        or os.path.exists("proof_manifest.json")
        or os.path.exists("bounds_manifest.json")
        or os.path.exists("lean4-proofs")
    ):
        return os.getcwd()
    return os.path.dirname(os.path.abspath(__file__))


CORE_THEOREMS = cert_util.CORE_THEOREMS
CONJECTURAL_THEOREMS = getattr(cert_util, "CONJECTURAL_THEOREMS", [])
ALLOWED_AXIOMS = cert_util.ALLOWED_AXIOMS
__version__ = "0.1.0"

TOP_LEVEL_MANIFESTS = (
    "env_manifest.json",
    "env_manifest.schema.json",
    "docs_manifest.json",
    "README.md",
    "AGENTS.md",
)

GHOST_PRUNING_BINDINGS = {
    "ruleA_safe": "UALBF.Engine.ruleA_safe",
    "ruleB_safe": "UALBF.Engine.ruleB_safe",
    "ruleA_pruning": "UALBF.Engine.ruleA_safe",
    "ruleB_pruning": "UALBF.Engine.ruleB_safe",
    "check_starvation_kill": "UALBF.QPN.AbundancyBound.abundancy_starvation",
    "check_abundancy_overflow": "UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
    "check_cdg_forced_kill": "UALBF.Engine.CyclotomicGraph.forced_inclusion",
    "lean_abundancy_starvation_theorem": "UALBF.QPN.AbundancyBound.lean_abundancy_starvation_theorem",
    "verify_starvation_pruning": "UALBF.QPN.AbundancyBound.verify_starvation_pruning",
    "is_starved": "UALBF.QPN.AbundancyBound.is_starved_bound",
    "is_cdg_forced_pruned": "UALBF.Engine.CyclotomicGraph.is_cdg_forced_pruned",
    "lemma_sigma_multiplicative": "UALBF.Engine.Bipartition.prefix_sigma_coprime",
    "lemma_coprime_implies_multiplicative_nonlinear": "UALBF.Engine.Bipartition.coprime_multiplicative_nonlinear",
    "lemma_coprime_implies_multiplicative": "UALBF.Engine.Bipartition.coprime_multiplicative",
    "lemma_disjoint_by_construction": "UALBF.Engine.Bipartition.disjoint_by_construction",
    "prasad_sunitha_bound_satisfied": "UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound",
    "verify_prasad_sunitha": "UALBF.QPN.PrasadSunitha.verify_prasad_sunitha",
    "screen_mod_8": "UALBF.QPN.TouchardQPN.screen_mod_8",
    "reachability_soundness": "UALBF.Engine.TouchardBridge.reachability_soundness",
    "is_valid_mod_8": "UALBF.QPN.Obstruction.is_valid_mod_8",
    "passes_raycast_sieve_spec": "UALBF.Engine.SieveSoundness.passes_raycast_sieve_spec",
    "verified_passes_raycast_sieve": "UALBF.Engine.SieveSoundness.verified_passes_raycast_sieve",
    "zsigmondy_preconditions_satisfied": "UALBF.Engine.CyclotomicGraph.zsigmondy_preconditions_satisfied",
    "proof_verify_zsigmondy_preconditions": "UALBF.Engine.CyclotomicGraph.proof_verify_zsigmondy_preconditions",
    "lemma_composite_has_prime_factor_le_sqrt": "UALBF.Pure.Arithmetic.lemma_composite_has_prime_factor_le_sqrt",
    "lemma_smallest_factor_is_prime": "UALBF.Pure.Arithmetic.lemma_smallest_factor_is_prime",
    "lemma_modpow_mod_divisibility": "UALBF.Pure.Arithmetic.lemma_modpow_mod_divisibility",
    "lemma_modpow_add_mul": "UALBF.Pure.Arithmetic.lemma_modpow_add_mul",
    "lemma_order_exists": "UALBF.Pure.Arithmetic.lemma_order_exists",
    "lemma_order_prime_factor": "UALBF.Pure.Arithmetic.lemma_order_prime_factor",
    "lemma_divisibility_bounds": "UALBF.Pure.Arithmetic.lemma_divisibility_bounds",
    "lemma_fermat_little_theorem": "UALBF.Pure.Arithmetic.lemma_fermat_little_theorem",
    "lemma_order_le_p_minus_1": "UALBF.Pure.Arithmetic.lemma_order_le_p_minus_1",
    "lemma_square_comparison_contradiction": "UALBF.Pure.Arithmetic.lemma_square_comparison_contradiction",
    "lemma_f_squared_gt_n_minus_1": "UALBF.Pure.Arithmetic.lemma_f_squared_gt_n_minus_1",
    "lemma_pocklington_certificate": "UALBF.Pure.Arithmetic.lemma_pocklington_certificate",
    "lemma_divisibility_transitive": "UALBF.Pure.Arithmetic.lemma_divisibility_transitive",
    "scale_bound_ceil": "UALBF.Fixed64.scaleBoundCeil_conservative",
}


def theorem_checksum(name, rel_file, status):
    # Find the ualbf-project directory relative to current working workspace
    base_dir = get_repo_root()
    file_path = os.path.join(base_dir, "lean4-proofs", rel_file)
    if os.path.exists(file_path):
        return hash_util.hash_file_bounded(file_path)
    else:
        # Fallback to metadata-based hash if the physical file does not exist (useful for testing/mock environments)
        return hash_util.hash_theorem_metadata(name, rel_file, status)


def compute_verus_hashes(verus_content):
    return cert_util.compute_verus_hashes(verus_content)


def walk_dir(top):
    visited = set()
    for root, dirs, files in os.walk(top, followlinks=True):
        try:
            st = os.stat(root)
            key = (st.st_dev, st.st_ino)
            if key in visited:
                dirs.clear()
                continue
            visited.add(key)
        except Exception:
            pass
        yield root, dirs, files


@contextlib.contextmanager
def offline_lake_manifest(cwd):
    manifest_path = os.path.join(cwd, "lake-manifest.json")
    lakefile_path = os.path.join(cwd, "lakefile.lean")

    manifest_bak = None
    lakefile_bak = None

    past = lean_util.get_lake_artifact_past_mtime(cwd, walk_dir)

    try:
        if os.path.exists(manifest_path):
            try:
                with open(manifest_path, "r", encoding="utf-8") as f:
                    manifest_content = f.read()
                    manifest_data = json.loads(manifest_content)

                has_git_pkg = any(
                    pkg.get("type") == "git"
                    for pkg in manifest_data.get("packages", [])
                )
                if has_git_pkg:
                    manifest_bak = manifest_content
                    for pkg in manifest_data.get("packages", []):
                        if pkg.get("type") == "git":
                            pkg["type"] = "path"
                            pkg["dir"] = f".lake/packages/{pkg['name']}"

                    with open(manifest_path, "w", encoding="utf-8") as f:
                        json.dump(manifest_data, f, indent=2)
                        f.write("\n")
                    os.utime(manifest_path, (past, past))
            except Exception as e:
                print(
                    f"Warning: Failed to patch lake-manifest.json: {e}",
                    file=sys.stderr,
                )

        if os.path.exists(lakefile_path):
            try:
                with open(lakefile_path, "r", encoding="utf-8") as f:
                    lakefile_content = f.read()
                if 'from git "' in lakefile_content:
                    lakefile_bak = lakefile_content
                    new_content = re.sub(
                        r"from git .*",
                        'from ".lake/packages/mathlib"',
                        lakefile_content,
                    )
                    with open(lakefile_path, "w", encoding="utf-8") as f:
                        f.write(new_content)
                    os.utime(lakefile_path, (past, past))
            except Exception as e:
                print(f"Warning: Failed to patch lakefile.lean: {e}", file=sys.stderr)

        yield
    finally:
        if manifest_bak is not None and os.path.exists(manifest_path):
            try:
                with open(manifest_path, "w", encoding="utf-8") as f:
                    f.write(manifest_bak)
                os.utime(manifest_path, (past, past))
            except Exception:
                pass
        if lakefile_bak is not None and os.path.exists(lakefile_path):
            try:
                with open(lakefile_path, "w", encoding="utf-8") as f:
                    f.write(lakefile_bak)
                os.utime(lakefile_path, (past, past))
            except Exception:
                pass


def check_lean_environment():
    if env_util.get_env_var("MOCK_LEAN"):
        print(
            "Fatal Error: MOCK_LEAN is forbidden. Real Lean 4 compiler verification is mandatory.",
            file=sys.stderr,
        )
        sys.exit(1)

    lean_sysroot = env_util.get_env_var("LEAN_SYSROOT")
    lean_found = False

    if lean_sysroot and lean_sysroot != "DUMMY":
        # Check if the sysroot actually exists and has a bin/lean
        lean_bin = os.path.join(lean_sysroot, "bin", "lean")
        if os.path.isfile(lean_bin) and os.access(lean_bin, os.X_OK):
            lean_found = True
        else:
            print(
                f"Warning: LEAN_SYSROOT is set to {lean_sysroot} but bin/lean was not found or is not executable.",
                file=sys.stderr,
            )

    if not lean_found and lean_sysroot != "DUMMY":
        try:
            result = subprocess.run(
                ["lean", "--print-prefix"], capture_output=True, text=True
            )
            if result.returncode == 0 and result.stdout.strip():
                lean_found = True
        except FileNotFoundError:
            pass

    env_util.check_deprecated_env_vars()

    if not lean_found:
        print(
            "Warning: Lean 4 compiler toolchain not found! The manifest has been tainted due to the missing compiler.",
            file=sys.stderr,
        )
        return False

    return True


def _emit_stage(message: str) -> None:
    """Emit a flushed progress stage header to stderr."""
    print(f"[auditor] {message}", file=sys.stderr, flush=True)


def _atomic_copy_file(src_path: str, dst_path: str) -> None:
    """Atomically copy src_path to dst_path using a temp file in dst_path's directory."""
    dst_abs = os.path.abspath(dst_path)
    dst_dir = os.path.dirname(dst_abs)
    os.makedirs(dst_dir, exist_ok=True)
    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb",
            dir=dst_dir,
            prefix=".proof_manifest.",
            suffix=".tmp",
            delete=False,
        ) as tmp_file:
            tmp_path = tmp_file.name
            with open(src_path, "rb") as src_file:
                shutil.copyfileobj(src_file, tmp_file)
            tmp_file.flush()
            os.fsync(tmp_file.fileno())
        os.replace(tmp_path, dst_abs)
    except Exception:
        if tmp_path and os.path.exists(tmp_path):
            try:
                os.unlink(tmp_path)
            except OSError:
                pass
        raise


def _compare_manifests(host_manifest_path: str, staging_manifest_path: str) -> bool:
    """
    Compare finalized staging manifest against host proof_manifest.json.
    Returns True if identical; otherwise prints actionable drift details to stderr and returns False.
    """
    if not os.path.exists(host_manifest_path):
        print(
            f"Error: Manifest drift detected: host manifest not found at '{host_manifest_path}'.",
            file=sys.stderr,
        )
        return False

    with open(host_manifest_path, "r", encoding="utf-8") as host_f:
        host_text = host_f.read()
    with open(staging_manifest_path, "r", encoding="utf-8") as staging_f:
        staging_text = staging_f.read()

    if host_text == staging_text:
        return True

    print(
        f"Error: Manifest drift detected between host '{host_manifest_path}' and freshly audited manifest.",
        file=sys.stderr,
    )
    try:
        host_json = json.loads(host_text)
        staging_json = json.loads(staging_text)
        if isinstance(host_json, dict) and isinstance(staging_json, dict):
            all_keys = sorted(set(host_json.keys()) | set(staging_json.keys()))
            changed_keys = [
                k for k in all_keys if host_json.get(k) != staging_json.get(k)
            ]
            if changed_keys:
                print(
                    f"Changed top-level manifest keys: {', '.join(changed_keys)}",
                    file=sys.stderr,
                )
    except Exception:
        pass

    diff_lines = list(
        difflib.unified_diff(
            host_text.splitlines(),
            staging_text.splitlines(),
            fromfile=host_manifest_path,
            tofile="staging/proof_manifest.json",
            lineterm="",
            n=2,
        )
    )
    max_diff_lines = 40
    for line in diff_lines[:max_diff_lines]:
        print(line, file=sys.stderr)
    if len(diff_lines) > max_diff_lines:
        print(
            f"... ({len(diff_lines) - max_diff_lines} more diff lines omitted)",
            file=sys.stderr,
        )
    return False


def _find_compiled_verification_lib(search_dirs):
    for d in search_dirs:
        for fname in ("libverification_lib.so", "libverification_lib.dylib"):
            candidate = os.path.join(d, fname)
            if os.path.isfile(candidate):
                return candidate
    return None


def ensure_verification_lib():
    repo_root = get_repo_root()
    verif_lib_dir = os.path.join(repo_root, "verification-lib")
    rel_target = os.path.join(repo_root, "target", "release")
    verif_target = os.path.join(verif_lib_dir, "target", "release")
    staged_so = os.path.join(repo_root, "verification_lib.so")
    manifest_path = os.path.join(repo_root, "Cargo.toml")
    os.makedirs(verif_target, exist_ok=True)
    os.makedirs(rel_target, exist_ok=True)

    search_dirs = [rel_target, verif_target]

    has_so = any(
        os.path.exists(os.path.join(d, f"libverification_lib.{ext}"))
        for d in search_dirs
        for ext in ["so", "dylib", "dll", "a"]
    )

    has_bin = any(
        os.path.exists(os.path.join(d, "verification_cli")) for d in search_dirs
    )

    has_staged_so = os.path.isfile(staged_so)

    if (not has_so or not has_bin or not has_staged_so) and os.path.isfile(
        manifest_path
    ):
        _emit_stage(
            "Stage: Building verification-lib and verification_cli via cargo..."
        )
        subprocess.run(
            [
                "cargo",
                "build",
                "--release",
                "--features",
                "python,signing,cli",
                "-p",
                "verification-lib",
                "--manifest-path",
                manifest_path,
            ],
            check=True,
        )

    for d_src, d_dst in [(rel_target, verif_target), (verif_target, rel_target)]:
        if os.path.exists(d_src):
            for f in os.listdir(d_src):
                if f.startswith("libverification_lib") or f.startswith(
                    "verification_cli"
                ):
                    src_f = os.path.join(d_src, f)
                    dst_f = os.path.join(d_dst, f)
                    if not os.path.exists(dst_f) and os.path.isfile(src_f):
                        try:
                            os.symlink(src_f, dst_f)
                        except Exception:
                            try:
                                shutil.copy2(src_f, dst_f)
                            except Exception:
                                pass

    compiled_so = _find_compiled_verification_lib(search_dirs)
    if compiled_so is not None:
        if os.path.islink(staged_so):
            os.unlink(staged_so)
        if not os.path.isfile(staged_so) or not os.path.samefile(
            compiled_so, staged_so
        ):
            shutil.copy2(compiled_so, staged_so)
        if not cert_util._has_verification_lib:
            cert_util.reload_verification_lib(repo_root)


def fetch_proofwidgets_assets(cwd=None, env=None):
    repo_root = get_repo_root()
    script_path = os.path.join(repo_root, "scripts", "fetch_proofwidgets_assets.sh")
    if not os.path.isfile(script_path):
        script_path = os.path.join(
            repo_root, "ualbf-project", "scripts", "fetch_proofwidgets_assets.sh"
        )

    if os.path.isfile(script_path):
        manifest_path = (
            os.path.join(cwd, "lake-manifest.json")
            if cwd
            else (
                os.path.join(repo_root, "lean4-proofs", "lake-manifest.json")
                if os.path.exists(
                    os.path.join(repo_root, "lean4-proofs", "lake-manifest.json")
                )
                else os.path.join(
                    repo_root, "ualbf-project", "lean4-proofs", "lake-manifest.json"
                )
            )
        )
        try:
            subprocess.run(
                ["bash", script_path, manifest_path],
                cwd=cwd or repo_root,
                env=env or os.environ.copy(),
                check=False,
            )
        except Exception as e:
            print(
                f"Warning: Failed to execute fetch_proofwidgets_assets.sh: {e}",
                file=sys.stderr,
            )


def _find_root_file(host_dir, name):
    """Locate a repo-root file next to or above host_dir, falling back to this
    script's own checkout when host_dir is outside the repository."""
    script_dir = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(host_dir, "..", name),
        os.path.join(host_dir, name),
        os.path.join(script_dir, "..", name),
        os.path.join(script_dir, name),
    ]
    for candidate in candidates:
        if os.path.exists(candidate):
            return os.path.abspath(candidate)
    return os.path.abspath(candidates[0])


def _setup_staging_workspace(host_dir, staging_dir):
    os.makedirs(staging_dir, exist_ok=True)

    def ignore_patterns(path, names):
        ignored = {
            ".git",
            ".pytest_cache",
            "__pycache__",
            ".mypy_cache",
            ".venv",
            "venv",
            ".direnv",
            "node_modules",
            "target",
            "build",
        }
        if ".lake" in names:
            ignored.add(".lake")
        return list(ignored)

    for item in os.listdir(host_dir):
        if item in (
            "target",
            "build",
            ".git",
            "__pycache__",
            ".pytest_cache",
            ".mypy_cache",
            ".venv",
            "venv",
        ):
            continue
        src_item = os.path.join(host_dir, item)
        dst_item = os.path.join(staging_dir, item)
        if os.path.islink(src_item):
            link_target = os.readlink(src_item)
            os.symlink(link_target, dst_item)
        elif os.path.isdir(src_item):
            shutil.copytree(src_item, dst_item, symlinks=True, ignore=ignore_patterns)
        else:
            shutil.copy2(src_item, dst_item)

    # Symlink prebuilt .lake directory into staging workspace to preserve prebuilt Lean objects and package dependencies
    host_lake = os.path.join(host_dir, "lean4-proofs", ".lake")
    staging_lake = os.path.join(staging_dir, "lean4-proofs", ".lake")
    if os.path.exists(host_lake) and not os.path.exists(staging_lake):
        try:
            os.symlink(host_lake, staging_lake)
        except Exception:
            pass

    # Symlink prebuilt verification_cli and libverification_lib binaries if present
    for rel_sub in ["target/release", "verification-lib/target/release"]:
        h_sub = os.path.join(host_dir, rel_sub)
        s_sub = os.path.join(staging_dir, rel_sub)
        if os.path.exists(h_sub):
            os.makedirs(s_sub, exist_ok=True)
            for f in os.listdir(h_sub):
                if f.startswith("verification_cli") or f.startswith(
                    "libverification_lib"
                ):
                    h_f = os.path.join(h_sub, f)
                    s_f = os.path.join(s_sub, f)
                    if os.path.isfile(h_f) and not os.path.exists(s_f):
                        try:
                            os.symlink(h_f, s_f)
                        except Exception:
                            shutil.copy2(h_f, s_f)

    # Copy parent root files and skill/workflow directories if present and not in staging_dir
    for parent_item in TOP_LEVEL_MANIFESTS + (".jules", ".github"):
        parent_path = _find_root_file(host_dir, parent_item)
        staging_target = os.path.join(staging_dir, parent_item)
        if os.path.exists(parent_path):
            if os.path.islink(staging_target) and not os.path.exists(staging_target):
                try:
                    os.unlink(staging_target)
                except Exception:
                    pass
            if not os.path.exists(staging_target):
                try:
                    if os.path.isdir(parent_path):
                        shutil.copytree(
                            parent_path,
                            staging_target,
                            symlinks=True,
                            ignore=ignore_patterns,
                        )
                    else:
                        shutil.copy2(parent_path, staging_target)
                except Exception:
                    pass

    # Copy parent semantic_verification_report.md if present and not in staging_dir
    parent_report = os.path.abspath(
        os.path.join(host_dir, "..", "semantic_verification_report.md")
    )
    if not os.path.exists(parent_report):
        parent_report = os.path.abspath(
            os.path.join(host_dir, "semantic_verification_report.md")
        )
    if os.path.exists(parent_report):
        staging_report = os.path.join(staging_dir, "semantic_verification_report.md")
        if os.path.islink(staging_report) and not os.path.exists(staging_report):
            try:
                os.unlink(staging_report)
            except Exception:
                pass
        if not os.path.exists(staging_report):
            try:
                shutil.copy2(parent_report, staging_report)
            except Exception:
                pass

    # Copy top-level manifests into staging directory (and ualbf-project subfolder if present)
    staging_dsts = [staging_dir]
    ualbf_sub = os.path.join(staging_dir, "ualbf-project")
    if os.path.isdir(ualbf_sub):
        staging_dsts.append(ualbf_sub)

    for manifest_file in TOP_LEVEL_MANIFESTS:
        parent_manifest = _find_root_file(host_dir, manifest_file)
        if os.path.exists(parent_manifest):
            for dst_d in staging_dsts:
                dst_p = os.path.join(dst_d, manifest_file)
                if os.path.islink(dst_p) and not os.path.exists(dst_p):
                    try:
                        os.unlink(dst_p)
                    except Exception:
                        pass
                if not os.path.exists(dst_p):
                    try:
                        shutil.copy2(parent_manifest, dst_p)
                    except Exception:
                        pass


MANIFEST_FAILURE_CATEGORIES = frozenset(
    {
        "manifest_drift",
        "cross_language_bindings",
        "unapproved_axiom_or_sorry",
        "unmanifested_proof_file",
    }
)
POLICY_FAILURE_CATEGORIES = frozenset(
    {
        "documentation",
        "imports",
        "config_error",
        "input_error",
    }
)


def _classify_audit_exit_code(failure_categories: dict[str, list[str]]) -> int:
    if any(cat in MANIFEST_FAILURE_CATEGORIES for cat in failure_categories):
        return cli_util.EXIT_MANIFEST_ERROR
    if any(cat in POLICY_FAILURE_CATEGORIES for cat in failure_categories):
        return cli_util.EXIT_CONFIG_ERROR
    return cli_util.EXIT_RUNTIME_IO_ERROR


def _build_audit_json_payload(
    *,
    check_mode: bool,
    exit_code: int,
    theorem_count: int | None,
    verified_logic_hash: str | None,
    verified_extension_hash: str | None,
    failure_categories: dict[str, list[str]],
    message: str | None = None,
    hint: str | None = None,
) -> dict:
    payload: dict = {
        "status": "ok" if exit_code == cli_util.EXIT_SUCCESS else "error",
        "tool": "auditor",
        "check_mode": bool(check_mode),
        "exit_code": exit_code,
        "theorem_count": theorem_count,
        "verified_logic_hash": verified_logic_hash,
        "verified_extension_hash": verified_extension_hash,
        "failure_categories": {
            cat: list(details) for cat, details in failure_categories.items()
        },
    }
    if message is not None:
        payload["message"] = message
    if hint is not None:
        payload["hint"] = hint
    return payload


def generate_manifest(check: bool = False, json_mode: bool = False):
    if env_util.get_env_var("UALBF_IN_STAGING_WORKSPACE"):
        return _generate_manifest_impl(check_mode=check, json_mode=json_mode)

    host_dir = get_repo_root()
    script_dir = os.path.dirname(os.path.abspath(__file__))
    if not (
        os.path.exists(os.path.join(host_dir, "proof_manifest.json"))
        or os.path.exists(os.path.join(host_dir, "bounds_manifest.json"))
        or os.path.exists(os.path.join(host_dir, "lean4-proofs"))
    ):
        if os.path.exists(os.path.join(script_dir, "proof_manifest.json")):
            host_dir = script_dir

    audit_id = uuid.uuid4().hex
    staging_dir = f"/tmp/ualbf_audit_{audit_id}"

    old_cwd = os.getcwd()
    old_env_staging = os.environ.get("UALBF_IN_STAGING_WORKSPACE")
    host_manifest = os.path.join(host_dir, "proof_manifest.json")
    commit_state = {"finalized": False}

    try:
        _setup_staging_workspace(host_dir, staging_dir)

        os.environ["UALBF_IN_STAGING_WORKSPACE"] = "1"
        os.chdir(staging_dir)

        try:
            return _generate_manifest_impl(
                check_mode=check,
                host_manifest_path=host_manifest,
                commit_state=commit_state,
                json_mode=json_mode,
            )
        finally:
            staging_manifest = os.path.join(staging_dir, "proof_manifest.json")
            if (
                not check
                and commit_state["finalized"]
                and os.path.exists(staging_manifest)
            ):
                _atomic_copy_file(staging_manifest, host_manifest)
    finally:
        os.chdir(old_cwd)
        if old_env_staging is None:
            os.environ.pop("UALBF_IN_STAGING_WORKSPACE", None)
        else:
            os.environ["UALBF_IN_STAGING_WORKSPACE"] = old_env_staging

        if os.path.exists(staging_dir):
            shutil.rmtree(staging_dir, ignore_errors=True)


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
        repo_root = get_repo_root()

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

    verify_cross_language_bindings(bindings, manifest, repo_root)

    return bindings


def _generate_manifest_impl(
    check_mode=False,
    host_manifest_path=None,
    commit_state=None,
    json_mode=False,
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
        )


def _generate_manifest_body(
    check_mode=False,
    host_manifest_path=None,
    commit_state=None,
    json_mode=False,
    json_out=None,
):
    failure_categories = {}

    def record_failure(category, detail=None):
        details = failure_categories.setdefault(category, [])
        if detail and detail not in details:
            details.append(detail)

    has_lean = check_lean_environment()
    if not has_lean:
        record_failure("missing_lean")
    manifest = {"theorems": []}

    repo_root = get_repo_root()
    cwd = (
        "lean4-proofs"
        if os.path.exists("lean4-proofs")
        else os.path.join(repo_root, "lean4-proofs")
    )

    # Load existing manifest to preserve statuses if Lean is missing and perform unmanifested file gate check
    old_manifest = {}
    existing_statuses = {}
    existing_entries = {}
    existing_manifest_status = None
    existing_registered_files = set()
    manifest_path = "proof_manifest.json"
    if os.path.exists(manifest_path):
        try:
            with open(manifest_path, "r", encoding="utf-8") as f:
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

    # Discover physical proof source files on disk
    proof_dir = os.path.join(repo_root, "lean4-proofs")
    disk_proof_files = [
        rel_path for _, rel_path in lean_util.iter_lean_proof_files(proof_dir)
    ]

    # Gate: Fail immediately if any unmanifested source file exists on disk
    if existing_registered_files and old_manifest.get("proof_files"):
        unmanifested = [
            df for df in disk_proof_files if df not in existing_registered_files
        ]
        if unmanifested:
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

    if not has_lean:
        if existing_manifest_status is not None:
            manifest["status"] = existing_manifest_status
        elif not existing_statuses:
            manifest["status"] = "unverified"

    # Check Lean axioms using the compiler

    # Robust touch logic to resolve Nix epoch mtimes mismatch and prevent Lean cache invalidation
    if has_lean:
        past = lean_util.get_lake_artifact_past_mtime(cwd, walk_dir)

        if os.path.exists(cwd):
            for root, dirs, files in os.walk(cwd):
                dirs[:] = [d for d in dirs if d != ".lake" and d != "build"]
                for d in dirs:
                    try:
                        d_path = os.path.join(root, d)
                        if os.path.islink(d_path):
                            continue
                        try:
                            st = os.stat(d_path)
                            os.chmod(d_path, st.st_mode | 0o200)
                        except Exception:
                            pass
                        os.utime(d_path, (past, past))
                    except Exception:
                        pass
                for f in files:
                    try:
                        f_path = os.path.join(root, f)
                        if os.path.islink(f_path):
                            continue
                        try:
                            st = os.stat(f_path)
                            os.chmod(f_path, st.st_mode | 0o200)
                        except Exception:
                            pass
                        os.utime(f_path, (past, past))
                    except Exception:
                        pass

    # Always build and stage verification_lib before Lean/Verus steps (even without Lean)
    ensure_verification_lib()
    # Pre-build the isolated target to avoid full environment checks and repeated builds
    if has_lean:
        env = os.environ.copy()
        lean_sysroot = env_util.get_env_var("LEAN_SYSROOT")
        if lean_sysroot:
            env["LEAN_SYSROOT"] = lean_sysroot
            env["PATH"] = f"{os.path.join(lean_sysroot, 'bin')}:{env.get('PATH', '')}"
        # Pre-fetch ProofWidgets JS assets before running Lake builds
        fetch_proofwidgets_assets(cwd, env)

        # Skip redundant Mathlib cache fetching and Lean rebuilding under GHA or when .lake/build already exists
        is_gha = os.environ.get("GITHUB_ACTIONS") == "true"
        lake_build_dir = os.path.join(cwd, ".lake", "build")
        if (
            not is_gha
            and not os.path.exists(lake_build_dir)
            and shutil.which("lake") is not None
        ):
            _emit_stage("Stage: Fetching Mathlib cache via lake exe cache get...")
            subprocess.run(
                ["lake", "exe", "cache", "get"], cwd=cwd, env=env, check=False
            )
            _emit_stage("Stage: Building ProofWidgets via lake build proofwidgets...")
            subprocess.run(
                ["lake", "build", "proofwidgets"], cwd=cwd, env=env, check=False
            )
            _emit_stage("Stage: Building Lean 4 proofs via lake build UALBF...")
            build_res = subprocess.run(
                ["lake", "build", "UALBF"], cwd=cwd, env=env, check=False
            )
            if build_res.returncode != 0:
                print("Error: Lean compilation failed during build.", file=sys.stderr)
                record_failure("lean_build", "lake build UALBF returned non-zero")

    theorem_statuses = {}
    if has_lean:
        lean_file = "find_axioms.lean"
        lean_path = os.path.join(cwd, lean_file)
        os.makedirs(os.path.dirname(os.path.abspath(lean_path)), exist_ok=True)
        with open(lean_path, "w", encoding="utf-8") as f:
            f.write("import UALBF\n")
            for thm in CORE_THEOREMS:
                f.write(f"#print axioms {thm}\n")
        try:
            os.utime(lean_path, (past, past))
        except Exception:
            pass

        # Construct LEAN_PATH and LD_LIBRARY_PATH to ensure Lean can locate prebuilt objects and native dynamic libraries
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
            for root, dirs, files in walk_dir(lake_dir):
                if os.path.basename(root) in ("lib", "lean"):
                    if root not in lean_path_dirs:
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

        repo_root = get_repo_root()
        cur_root = os.getcwd()
        cwd_parent = os.path.dirname(os.path.abspath(cwd))

        project_roots = [cur_root, repo_root, cwd_parent]
        dynlib_scan_dirs = []
        for pr in project_roots:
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
            + [
                os.path.abspath(os.path.join(cwd, ".lake", "build", "lib")),
            ]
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

        result = None
        output = ""
        lean_timed_out = False
        with offline_lake_manifest(cwd):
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
                            timeout=30,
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
                            timeout=30,
                        )
                        if res_direct.returncode == 0:
                            result = res_direct
                            output = res_direct.stdout + res_direct.stderr
                except Exception:
                    pass

            if result is None:
                _emit_stage(
                    "Stage: Extracting Lean 4 theorem axioms via lake env lean..."
                )
                try:
                    result = subprocess.run(
                        ["lake", "env", "lean", lean_file],
                        cwd=cwd,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                except subprocess.TimeoutExpired:
                    print(
                        "Error: 'lake env lean' timed out after 30 seconds during axiom extraction.",
                        file=sys.stderr,
                    )
                    lean_timed_out = True
                    record_failure(
                        "lean_timeout", "'lake env lean' timed out after 30 seconds"
                    )
                    result = subprocess.CompletedProcess(
                        args=["lake", "env", "lean", lean_file],
                        returncode=1,
                        stdout="",
                        stderr="Error: Lean axiom extraction timed out.",
                    )
                output = result.stdout + result.stderr

        has_any_thm_matched = any(
            f"'{thm}' depends on axioms:" in output
            or f"{thm}' depends on axioms:" in output
            or f"{thm} depends on axioms:" in output
            or f"'{thm.split('.')[-1]}' depends on axioms:" in output
            or f"{thm.split('.')[-1]}' depends on axioms:" in output
            or f"{thm.split('.')[-1]} depends on axioms:" in output
            for thm in CORE_THEOREMS
        )

        # cleanup
        if os.path.exists(lean_path):
            os.remove(lean_path)

        for thm in CORE_THEOREMS:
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
                # If there was a hard failure and the theorem isn't even in output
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
            if idx == -1 and not has_any_thm_matched:
                # Fallback for mock environments / unit tests where stdout is a single generic depends on axioms list without theorem names
                if "depends on axioms:" in output:
                    idx = output.find("depends on axioms:")

            if idx == -1:
                # Theorem header missing from output: fail closed by marking as error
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
                            record_failure(
                                "unapproved_axiom_or_sorry", f"{thm} (sorryAx)"
                            )
                            break
                        elif ax not in [
                            "propext",
                            "Classical.choice",
                            "Quot.sound",
                        ]:
                            status = "axiom"
                            if thm not in ALLOWED_AXIOMS and ax not in ALLOWED_AXIOMS:
                                record_failure(
                                    "unapproved_axiom_or_sorry", f"{thm} ({ax})"
                                )
                            break
                    theorem_statuses[thm] = status
                else:
                    theorem_statuses[thm] = "error"
                    if not lean_timed_out:
                        record_failure("lean_resolution", thm)

    for thm in CORE_THEOREMS:
        rel_file = lean_util.resolve_theorem_file(
            thm, cwd, proof_dir, disk_proof_files, "UALBF.lean"
        )

        if not has_lean:
            status = existing_statuses.get(thm, "unverified")
        else:
            status = theorem_statuses.get(thm, "error")

        checksum = theorem_checksum(thm, rel_file, status)

        manifest["theorems"].append(
            {"name": thm, "file": rel_file, "status": status, "checksum": checksum}
        )

    for thm in CONJECTURAL_THEOREMS:
        rel_file = lean_util.resolve_theorem_file(
            thm, cwd, proof_dir, disk_proof_files, "UALBF/Pure/ABCConjecture.lean"
        )
        status = "conjectural"
        existing_entry = existing_entries.get(thm, {})
        hyp = existing_entry.get("hypothesis_dependency", "ABCConjectureStatement")
        checksum = theorem_checksum(thm, rel_file, status)

        entry = {
            "name": thm,
            "file": rel_file,
            "status": status,
            "hypothesis_dependency": hyp,
            "checksum": checksum,
        }
        manifest["theorems"].append(entry)

    # Discover and incorporate Lean AST source code axioms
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
            checksum = theorem_checksum(ax_name, ax_file, status)
            manifest["theorems"].append(
                {
                    "name": ax_name,
                    "file": ax_file,
                    "status": status,
                    "checksum": checksum,
                }
            )
            if has_lean and ax_name not in ALLOWED_AXIOMS:
                record_failure("unapproved_axiom_or_sorry", ax_name)

    # Scan and hash all proof files
    proof_dir = os.path.join(repo_root, "lean4-proofs")
    proof_files = [
        {"file": rel_path, "checksum": hash_util.hash_file_bounded(full_path)}
        for full_path, rel_path in lean_util.iter_lean_proof_files(proof_dir)
    ]
    manifest["proof_files"] = sorted(proof_files, key=lambda x: x["file"])

    # Compute bounds_manifest.json hash and validate trial_division_limit against ManifestConstants.lean
    bounds_manifest_path = os.path.join(repo_root, "bounds_manifest.json")
    if os.path.exists(bounds_manifest_path):
        bounds_hash = hash_util.hash_file_bounded(bounds_manifest_path)
        manifest["bounds_manifest_hash"] = bounds_hash

        manifest_constants_lean = os.path.join(
            repo_root, "lean4-proofs", "UALBF", "ManifestConstants.lean"
        )
        if os.path.exists(manifest_constants_lean):
            with open(manifest_constants_lean, "r", encoding="utf-8") as f:
                lean_constants_content = f.read()

            match = re.search(
                r"def TRIAL_DIVISION_LIMIT\s*:\s*Nat\s*:=\s*(\d+)",
                lean_constants_content,
            )
            if match:
                lean_trial_limit = int(match.group(1))
                trial_limit = None
                try:
                    with open(bounds_manifest_path, "r", encoding="utf-8") as f:
                        bounds_json = json.load(f)
                    trial_limit = (
                        bounds_json.get("search_bounds", {})
                        .get("trial_division_limit", {})
                        .get("value")
                    )
                except Exception:
                    pass

                if trial_limit is None or lean_trial_limit != trial_limit:
                    print(
                        f"ERROR: trial_division_limit mismatch! bounds_manifest.json: {trial_limit}, ManifestConstants.lean: {lean_trial_limit}",
                        file=sys.stderr,
                    )
                    sys.exit(1)
    else:
        print(
            f"Warning: bounds_manifest.json not found at {bounds_manifest_path}",
            file=sys.stderr,
        )

    # Populate ghost_pruning_bindings mapping every ghost function to its Lean theorem checksum
    thm_checksum_map = {t["name"]: t["checksum"] for t in manifest.get("theorems", [])}
    ghost_bindings = {}
    for fn, lean_thm in GHOST_PRUNING_BINDINGS.items():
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

    # Populate cross_language_bindings from semantic_verification_report.md
    report_path = os.path.join(repo_root, "semantic_verification_report.md")
    if not os.path.exists(report_path):
        report_path = os.path.join(cwd, "semantic_verification_report.md")

    if os.path.exists(report_path):
        try:
            cross_bindings = parse_semantic_verification_report(
                report_path, manifest, repo_root
            )
            manifest["cross_language_bindings"] = cross_bindings
        except Exception as e:
            print(f"Error validating cross_language_bindings: {e}", file=sys.stderr)
            record_failure("cross_language_bindings", str(e))
            manifest["cross_language_bindings"] = []
    else:
        manifest["cross_language_bindings"] = []

    # To avoid cyclic hashing (hash changing every time it is injected), we must compute the hash on a deterministic version of the file.
    manifest["verified_logic_hash"] = "0" * 64
    manifest["verified_extension_hash"] = "0" * 64
    with open("proof_manifest.json", "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")

    # Use verification-cli to compute the unified verified_logic_hash
    repo_root = get_repo_root()
    if os.path.exists(os.path.join(repo_root, "Cargo.toml")):
        candidate_cli_paths = [
            os.path.join(repo_root, "target", "release", "verification_cli"),
            os.path.join(
                os.path.dirname(repo_root), "target", "release", "verification_cli"
            ),
            os.path.join(
                repo_root, "verification-lib", "target", "release", "verification_cli"
            ),
        ]
        cli_path = None
        for cand in candidate_cli_paths:
            if os.path.exists(cand):
                cli_path = cand
                break

        # Fallback to cargo if binary is not pre-compiled
        _emit_stage("Stage: Computing verified_logic_hash via verification_cli...")
        result = None
        if cli_path and os.path.exists(cli_path):
            result = subprocess.run(
                [cli_path, "hash-tcb", repo_root], capture_output=True, text=True
            )
        if not result or result.returncode != 0:
            # Note: the constraints mention not requiring rust toolchain during *verification*,
            # but the auditor is an internal dev tool run by `make audit`, so cargo run is okay here.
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
                ],
                capture_output=True,
                text=True,
            )

        if result.returncode != 0:
            raise RuntimeError(
                f"Failed to compute verified_logic_hash: {result.stderr}"
            )

        if not cli_path:
            for cand in candidate_cli_paths:
                if os.path.exists(cand):
                    cli_path = cand
                    break

        logic_hash = result.stdout.strip()
        manifest["verified_logic_hash"] = logic_hash

        # Compute extension hash
        _emit_stage("Stage: Computing verified_extension_hash via verification_cli...")
        result_ext = None
        if cli_path and os.path.exists(cli_path):
            result_ext = subprocess.run(
                [cli_path, "hash-tcb", repo_root, "--extension"],
                capture_output=True,
                text=True,
            )
        if not result_ext or result_ext.returncode != 0:
            result_ext = subprocess.run(
                [
                    "cargo",
                    "run",
                    "--release",
                    "--features",
                    "signing,cli",
                    "--manifest-path",
                    os.path.join(
                        repo_root,
                        "Cargo.toml",
                    ),
                    "-p",
                    "verification-lib",
                    "--bin",
                    "verification_cli",
                    "--",
                    "hash-tcb",
                    repo_root,
                    "--extension",
                ],
                capture_output=True,
                text=True,
            )

        if result_ext.returncode != 0:
            raise RuntimeError(
                f"Failed to compute verified_extension_hash: {result_ext.stderr}"
            )

        ext_hash = result_ext.stdout.strip()
        manifest["verified_extension_hash"] = ext_hash

    with open("proof_manifest.json", "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")

    if commit_state is not None:
        commit_state["finalized"] = True

    doc_check_passed = check_documentation(manifest)
    if not doc_check_passed:
        record_failure("documentation")

    imports_passed = check_imports(repo_root)
    if not imports_passed:
        record_failure("imports")

    if check_mode and host_manifest_path is not None:
        if not _compare_manifests(host_manifest_path, "proof_manifest.json"):
            record_failure("manifest_drift")

    if failure_categories:
        category_messages = {
            "missing_lean": "Error: Manifest generation failed / tainted due to missing Lean compiler.",
            "lean_build": "Error: Lean build failed during 'lake build UALBF'.",
            "lean_timeout": "Error: Lean axiom extraction timed out after 30 seconds.",
            "lean_resolution": "Error: Lean theorem resolution failed for one or more CORE_THEOREMS.",
            "unapproved_axiom_or_sorry": "Error: Unproven placeholders ('sorry' or 'axiom') detected in CORE_THEOREMS.",
            "cross_language_bindings": "Error: Cross-language binding verification failed against semantic_verification_report.md.",
            "documentation": "Error: Documentation consistency checks failed.",
            "imports": "Error: Python import policy checks failed.",
            "manifest_drift": "Error: proof_manifest.json is out of sync with the current workspace. Run 'python3 auditor.py' to update it.",
        }
        for category, details in failure_categories.items():
            msg = category_messages.get(category, f"Error: Audit failed ({category}).")
            if details and category in (
                "lean_resolution",
                "unapproved_axiom_or_sorry",
            ):
                preview = ", ".join(details[:5])
                if len(details) > 5:
                    preview += f", ... (+{len(details) - 5} more)"
                print(f"{msg} [{preview}]", file=sys.stderr)
            else:
                print(msg, file=sys.stderr)
        if json_mode:
            exit_code = _classify_audit_exit_code(failure_categories)
            payload = _build_audit_json_payload(
                check_mode=check_mode,
                exit_code=exit_code,
                theorem_count=len(manifest.get("theorems", [])),
                verified_logic_hash=manifest.get("verified_logic_hash"),
                verified_extension_hash=manifest.get("verified_extension_hash"),
                failure_categories=failure_categories,
            )
            cli_util.emit_json_result(payload, stream=json_out)
            sys.exit(exit_code)
        sys.exit(1)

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


def check_documentation(manifest, repo_root=None):
    if repo_root is None:
        repo_root = get_repo_root()

    cand_staging = os.path.join(repo_root, "docs_manifest.json")
    cand_parent = os.path.abspath(os.path.join(repo_root, "..", "docs_manifest.json"))
    if os.path.exists(cand_staging):
        manifest_path = cand_staging
        manifest_dir = repo_root
    elif os.path.exists(cand_parent):
        manifest_path = cand_parent
        manifest_dir = os.path.dirname(cand_parent)
    else:
        manifest_path = cand_parent
        manifest_dir = os.path.dirname(cand_parent)

    # Build a file and directory cache for flexible document path resolution
    all_files_cache = {}
    all_dirs_cache = {}
    exclude_dirs = {
        ".lake",
        "target",
        ".git",
        "build",
        ".pytest_cache",
        "node_modules",
        "venv",
        ".venv",
        ".direnv",
        "lean-built",
        "result",
        ".mypy_cache",
        "test-env",
        "test_env",
        "env",
        ".env",
    }
    for root, dirs, files in os.walk(manifest_dir):
        dirs[:] = [d for d in dirs if d not in exclude_dirs]
        for f in files:
            if f not in all_files_cache:
                all_files_cache[f] = []
            all_files_cache[f].append(os.path.join(root, f))
        for d in dirs:
            if d not in all_dirs_cache:
                all_dirs_cache[d] = []
            all_dirs_cache[d].append(os.path.join(root, d))

    def resolve_target_path(doc_path, target):
        target = target.rstrip("/")
        if not target:
            return True
        # 1. Try relative path from doc
        target_file_rel = os.path.join(os.path.dirname(doc_path), target)
        if os.path.exists(target_file_rel):
            return True
        # 2. Try absolute repo path
        target_repo_rel = os.path.join(manifest_dir, target.lstrip("/"))
        if os.path.exists(target_repo_rel):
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
        # 3. Suffix matching via cache
        target_base = os.path.basename(target)
        if (
            target_base in ["profile.json", "checkpoint.json"]
            or f"{target_base}.template" in all_files_cache
        ):
            return True
        if target_base in all_files_cache:
            for full_path in all_files_cache[target_base]:
                normalized_full = full_path.replace("\\", "/")
                normalized_target = target.replace("\\", "/")
                if normalized_full.endswith(normalized_target):
                    return True
        if target_base in all_dirs_cache:
            for full_path in all_dirs_cache[target_base]:
                normalized_full = full_path.replace("\\", "/")
                normalized_target = target.replace("\\", "/")
                if normalized_full.endswith(normalized_target):
                    return True
        return False

    docs_to_check = []
    try:
        with open(manifest_path, "r", encoding="utf-8") as f:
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
            doc_path = os.path.abspath(os.path.join(manifest_dir, key))
            docs_to_check.append((doc_path, classification))

    manifest_thm_statuses = {}
    manifest_symbols = set()

    for thm in manifest.get("theorems", []):
        name = thm.get("name", "")
        status = thm.get("status", "unverified")
        manifest_thm_statuses[name] = status
        short_name = name.split(".")[-1]
        manifest_thm_statuses[short_name] = status
        manifest_symbols.add(name)
        manifest_symbols.add(short_name)

    for fn in manifest.get("verus_hashes", {}).keys():
        manifest_symbols.add(fn)
        manifest_symbols.add(fn.split("::")[-1])

    for fn in manifest.get("ghost_pruning_bindings", {}).keys():
        manifest_symbols.add(fn)

    for binding in manifest.get("cross_language_bindings", []):
        for sym in binding.get("lean_symbols", []):
            manifest_symbols.add(sym)
            manifest_symbols.add(sym.split(".")[-1])
        for v_id in binding.get("verus_identifiers", []):
            manifest_symbols.add(v_id)
            manifest_symbols.add(v_id.split("::")[-1])
        for r_fn in binding.get("rust_functions", []):
            manifest_symbols.add(r_fn)
            manifest_symbols.add(r_fn.split("::")[-1])

    strict_manifest_symbols = set()
    for thm_name in list(CORE_THEOREMS) + list(CONJECTURAL_THEOREMS):
        strict_manifest_symbols.add(thm_name)
        strict_manifest_symbols.add(thm_name.split(".")[-1])
    for spec_name in manifest.get("verus_hashes", {}).keys():
        strict_manifest_symbols.add(spec_name)
        strict_manifest_symbols.add(spec_name.split("::")[-1])

    valid_symbols = set(manifest_symbols)
    for thm in list(CORE_THEOREMS) + list(CONJECTURAL_THEOREMS):
        valid_symbols.add(thm)
        valid_symbols.add(thm.split(".")[-1])

    for fn in manifest.get("verus_hashes", {}).keys():
        valid_symbols.add(fn)
        valid_symbols.add(fn.split("::")[-1])

    rust_regex = re.compile(
        r"^\s*(?:pub(?:\s*\([^)]+\))?\s+)?(?:unsafe|open|closed|exec|spec|proof|\s)*(?:fn|struct|enum|const|mod|trait|type)\s+([a-zA-Z0-9_]+)",
        re.MULTILINE,
    )

    all_repo_files = set()
    all_repo_dirs = set()
    exclude_dirs = {
        ".lake",
        "target",
        ".git",
        "build",
        ".pytest_cache",
        "node_modules",
        "venv",
        ".venv",
        ".direnv",
        "lean-built",
        "result",
        ".mypy_cache",
        "test-env",
        "test_env",
        "env",
        ".env",
    }
    for root, dirs, files in os.walk(manifest_dir):
        dirs[:] = [d for d in dirs if d not in exclude_dirs]
        all_repo_dirs.add(os.path.abspath(root))
        for file in files:
            file_path = os.path.join(root, file)
            all_repo_files.add(os.path.abspath(file_path))
            if file.endswith(".lean"):
                try:
                    with open(file_path, "r", encoding="utf-8") as f:
                        content = f.read()
                    stripped = strip_comments(content, file)
                    fqns = extract_fqns_from_lean_content(stripped)
                    for fqn in fqns:
                        parts = fqn.split(".")
                        for i in range(len(parts)):
                            sub_fqn = ".".join(parts[i:])
                            valid_symbols.add(sub_fqn)
                            valid_symbols.add(sub_fqn.replace(".", "::"))
                except Exception:
                    pass
            elif file.endswith(".rs"):
                try:
                    with open(file_path, "r", encoding="utf-8") as f:
                        found_syms = rust_regex.findall(f.read())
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
                        mod_names.add("math")
                        mod_names.add("math_utils")

                    for sym in found_syms:
                        valid_symbols.add(sym)
                        for mname in mod_names:
                            valid_symbols.add(f"{mname}::{sym}")
                            valid_symbols.add(f"{mname}.{sym}")
                except Exception:
                    pass
            elif file.endswith(".py"):
                try:
                    with open(file_path, "r", encoding="utf-8") as f:
                        tree = ast.parse(f.read(), filename=file_path)
                    for node in ast.walk(tree):
                        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                            valid_symbols.add(node.name)
                except Exception:
                    pass

    try:
        possible_env_manifests = [
            os.path.join(manifest_dir, "env_manifest.json"),
            os.path.join(os.path.dirname(manifest_dir), "env_manifest.json"),
        ]
        env_manifest_path = next(
            (p for p in possible_env_manifests if os.path.exists(p)), None
        )
        if env_manifest_path:
            with open(env_manifest_path, "r", encoding="utf-8") as emf:
                env_data = json.load(emf)
                for env_k in env_data.keys():
                    valid_symbols.add(env_k)
    except Exception:
        pass

    ignore_symbols = {
        "profile.json",
        "null",
        "path",
        "boolean",
        "integer",
        "float",
        "active",
        "deprecated",
        "internal",
        "u8",
        "u16",
        "u32",
        "u64",
        "u128",
        "usize",
        "i8",
        "i16",
        "i32",
        "i64",
        "i128",
        "isize",
        "f32",
        "f64",
        "bool",
        "str",
        "String",
        "Option",
        "Result",
        "Vec",
        "Box",
        "rug",
        "Rational",
        "Float",
        "make",
        "cargo",
        "lake",
        "python",
        "bash",
        "sh",
        "Prop",
        "def",
        "sorry",
        "axiom",
        "linarith",
        "native_decide",
        "decide",
        "norm_num",
        "rfl",
        "Mathlib",
        "widgetJsAll",
        "rayon",
        "None",
        "Some",
        "Ok",
        "Err",
        "true",
        "false",
        "set_option",
        "exact",
        "unusedVariables",
        "unreachableTactic",
        "import",
        "open",
        "mut",
        "primal",
        "prime_factorization",
        "z3",
        "curses",
        "q",
        "Q",
        "r",
        "l",
        "is_axiomatic",
    }
    ignore_symbols.update(SAFE_COMMON_WORDS)

    errors = []

    for doc_path, classification in docs_to_check:
        if not os.path.exists(doc_path):
            continue

        if not doc_path.endswith(".md"):
            continue

        try:
            with open(doc_path, "r", encoding="utf-8") as f:
                lines = f.readlines()
        except Exception:
            continue

        doc_rel_to_repo = os.path.relpath(doc_path, manifest_dir)

        in_code_block = False
        for i, line in enumerate(lines):
            stripped_line = line.strip()
            if stripped_line.startswith("```"):
                in_code_block = not in_code_block
                continue
            if in_code_block:
                continue

            for link in re.findall(r"\[[^\]]+\]\(([^)]+)\)", line):
                if link.startswith("http"):
                    continue
                if link.startswith("file:///"):
                    errors.append(
                        f"[DOC CHECK ERROR] {doc_rel_to_repo}:{i+1} - Invalid file path: '{link}'"
                    )
                    continue

                target = link.split("#")[0]
                if not target:
                    continue

                if not resolve_target_path(doc_path, target):
                    errors.append(
                        f"[DOC CHECK ERROR] {doc_rel_to_repo}:{i+1} - Invalid file path: '{link}'"
                    )

            # Backticked and symbol checks for authoritative files
            if classification == "authoritative":
                line_no_bt = re.sub(r"`[^`]+`", "", line)
                for sym in strict_manifest_symbols:
                    if (
                        len(sym) > 3
                        and sym not in ignore_symbols
                        and sym.lower() not in ignore_symbols
                    ):
                        if sym in line_no_bt and re.search(
                            r"\b" + re.escape(sym) + r"\b", line_no_bt
                        ):
                            errors.append(
                                f"[DOC CHECK ERROR] {doc_rel_to_repo}:{i+1} - Static unquoted symbol reference detected (must use backticks): '{sym}'"
                            )

                for bt in re.findall(r"`([^`]+)`", line):
                    if "/" in bt or bt.endswith(
                        (
                            ".rs",
                            ".md",
                            ".lean",
                            ".json",
                            ".c",
                            ".h",
                            ".toml",
                            ".tex",
                            ".py",
                        )
                    ):
                        target = bt.split("#")[0].split(":")[0]
                        if not target:
                            continue
                        if (
                            target in ignore_symbols
                            or bt in ignore_symbols
                            or os.path.basename(target) in ignore_symbols
                        ):
                            continue
                        if not resolve_target_path(doc_path, target):
                            errors.append(
                                f"[DOC CHECK ERROR] {doc_rel_to_repo}:{i+1} - Invalid file path: '{bt}'"
                            )
                    elif re.match(r"^[a-zA-Z_][a-zA-Z0-9_::\.]*(?:\(\))?$", bt):
                        clean_bt = bt.removesuffix("()")
                        clean_bt_lower = clean_bt.lower()

                        if (
                            clean_bt in ignore_symbols
                            or clean_bt_lower in ignore_symbols
                        ):
                            continue

                        is_qualified = "." in clean_bt or "::" in clean_bt
                        if is_qualified:
                            parts = re.split(r"::|\.", clean_bt)
                            if any(
                                p in ignore_symbols or p.lower() in ignore_symbols
                                for p in parts
                            ):
                                continue

                            dot_path = clean_bt.replace("::", ".")
                            colon_path = clean_bt.replace(".", "::")
                            dot_path_lower = dot_path.lower()
                            colon_path_lower = colon_path.lower()

                            thm_status = manifest_thm_statuses.get(
                                clean_bt
                            ) or manifest_thm_statuses.get(dot_path)
                            if thm_status is not None and thm_status not in (
                                "proven",
                                "conjectural",
                            ):
                                errors.append(
                                    f"[DOC CHECK ERROR] {doc_rel_to_repo}:{i+1} - Unproven or status-tainted theorem symbol referenced in authoritative documentation: '{bt}' (status: {thm_status})"
                                )
                                continue

                            if (
                                clean_bt not in manifest_symbols
                                and clean_bt_lower not in manifest_symbols
                                and dot_path not in manifest_symbols
                                and dot_path_lower not in manifest_symbols
                                and colon_path not in manifest_symbols
                                and colon_path_lower not in manifest_symbols
                                and clean_bt not in valid_symbols
                                and clean_bt_lower not in valid_symbols
                                and dot_path not in valid_symbols
                                and dot_path_lower not in valid_symbols
                                and colon_path not in valid_symbols
                                and colon_path_lower not in valid_symbols
                            ):
                                errors.append(
                                    f"[DOC CHECK ERROR] {doc_rel_to_repo}:{i+1} - Invalid code symbol: '{bt}'"
                                )
                        else:
                            ident = clean_bt
                            ident_lower = clean_bt_lower

                            if ident in ignore_symbols or ident_lower in ignore_symbols:
                                continue

                            thm_status = manifest_thm_statuses.get(ident)
                            if thm_status is not None and thm_status not in (
                                "proven",
                                "conjectural",
                            ):
                                errors.append(
                                    f"[DOC CHECK ERROR] {doc_rel_to_repo}:{i+1} - Unproven or status-tainted theorem symbol referenced in authoritative documentation: '{bt}' (status: {thm_status})"
                                )
                                continue

                            if (
                                ident not in manifest_symbols
                                and ident_lower not in manifest_symbols
                                and ident not in valid_symbols
                                and ident_lower not in valid_symbols
                            ):
                                errors.append(
                                    f"[DOC CHECK ERROR] {doc_rel_to_repo}:{i+1} - Invalid code symbol: '{bt}'"
                                )

    report_path = os.path.join(repo_root, "semantic_verification_report.md")
    if not os.path.exists(report_path):
        report_path = os.path.join(manifest_dir, "semantic_verification_report.md")

    if os.path.exists(report_path) and "cross_language_bindings" in manifest:
        manifest_cross = manifest.get("cross_language_bindings", [])
        try:
            parsed_cross = parse_semantic_verification_report(
                report_path, manifest, repo_root
            )
            if len(parsed_cross) != len(manifest_cross):
                errors.append(
                    f"[DOC CHECK ERROR] semantic_verification_report.md section count ({len(parsed_cross)}) does not match proof_manifest.json cross_language_bindings ({len(manifest_cross)})."
                )
            else:
                for p_item, m_item in zip(parsed_cross, manifest_cross):
                    if p_item.get("section") != m_item.get("section"):
                        errors.append(
                            f"[DOC CHECK ERROR] Cross-language binding section title mismatch: '{p_item.get('section')}' vs '{m_item.get('section')}'"
                        )
                    if p_item.get("lean_symbols") != m_item.get("lean_symbols"):
                        errors.append(
                            f"[DOC CHECK ERROR] Cross-language binding lean_symbols mismatch in '{p_item.get('section')}': {p_item.get('lean_symbols')} vs {m_item.get('lean_symbols')}"
                        )
                    if p_item.get("verus_identifiers") != m_item.get(
                        "verus_identifiers"
                    ):
                        errors.append(
                            f"[DOC CHECK ERROR] Cross-language binding verus_identifiers mismatch in '{p_item.get('section')}': {p_item.get('verus_identifiers')} vs {m_item.get('verus_identifiers')}"
                        )
                    if p_item.get("rust_functions") != m_item.get("rust_functions"):
                        errors.append(
                            f"[DOC CHECK ERROR] Cross-language binding rust_functions mismatch in '{p_item.get('section')}': {p_item.get('rust_functions')} vs {m_item.get('rust_functions')}"
                        )
        except Exception as ex:
            errors.append(
                f"[DOC CHECK ERROR] Error validating semantic_verification_report.md cross-language bindings: {ex}"
            )

    for e in errors:
        print(e, file=sys.stderr)

    return len(errors) == 0


def check_imports(repo_root):
    errors = []
    exclude_dirs = {
        ".lake",
        "target",
        ".git",
        "build",
        ".pytest_cache",
        "node_modules",
        "venv",
        ".venv",
        ".direnv",
        "lean-built",
        "result",
        ".mypy_cache",
        "test-env",
        "test_env",
        "env",
        ".env",
    }
    for root, dirs, files in os.walk(repo_root):
        dirs[:] = [d for d in dirs if d not in exclude_dirs]
        if (
            "lean4-proofs" in root
            or "verification-lib" in root
            or "rust-engine" in root
            or "tests" in root
            or "scripts" in root
            or "prototypes" in root
            or "experimental" in root
            or "paper" in root
        ):
            continue
        for file in files:
            if not file.endswith(".py"):
                continue
            path = os.path.join(root, file)
            with open(path, "r", encoding="utf-8") as f:
                content = f.read()
            try:
                tree = ast.parse(content, filename=path)
            except SyntaxError:
                continue

            for node in ast.walk(tree):
                for child in ast.iter_child_nodes(node):
                    child.parent = node

            for node in ast.walk(tree):
                if isinstance(node, (ast.Import, ast.ImportFrom)):
                    # Check verification_lib
                    is_verif = False
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            if alias.name == "verification_lib":
                                is_verif = True
                    elif isinstance(node, ast.ImportFrom):
                        if node.module == "verification_lib":
                            is_verif = True
                    if is_verif and not path.endswith("cert_util.py"):
                        errors.append(
                            f"[IMPORT ERROR] {os.path.relpath(path, repo_root)}:{node.lineno} - Direct import of verification_lib is forbidden outside of cert_util.py"
                        )

                    # Check nesting
                    curr = getattr(node, "parent", None)
                    is_nested = False
                    while curr is not None:
                        if isinstance(
                            curr, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
                        ):
                            is_nested = True
                            break
                        curr = getattr(curr, "parent", None)
                    if is_nested:
                        errors.append(
                            f"[IMPORT ERROR] {os.path.relpath(path, repo_root)}:{node.lineno} - Non-top-level import detected"
                        )

    if errors:
        for e in errors:
            print(e, file=sys.stderr)
        return False
    return True


def build_arg_parser():
    parser = argparse.ArgumentParser(
        description=(
            "Audit UALBF Lean 4 proofs, Verus specifications, and bounds manifests. "
            "By default, runs the full audit and regenerates proof_manifest.json in-place."
        )
    )
    parser.add_argument(
        "--check",
        action="store_true",
        default=False,
        help=(
            "Run the full audit in staging without modifying proof_manifest.json, "
            "and exit 1 if proof_manifest.json is missing, out of sync, or if any audit check fails."
        ),
    )
    parser.add_argument(
        "--json",
        action="store_true",
        default=False,
        help=(
            "Emit a machine-readable JSON audit result on stdout (keeping stage logs on stderr) "
            "and exit with typed exit codes."
        ),
    )
    parser.add_argument(
        "--version",
        action="version",
        version=f"%(prog)s {__version__}",
    )
    return parser


def parse_args(argv=None):
    return build_arg_parser().parse_args(argv)


def _format_cli_command(cmd) -> str:
    if isinstance(cmd, (list, tuple)):
        return " ".join(str(part) for part in cmd)
    return str(cmd)


def _run_audit_cli(argv=None, parsed_args=None) -> int:
    args = parsed_args if parsed_args is not None else parse_args(argv)
    script_dir = os.path.dirname(os.path.abspath(__file__))
    if not (
        os.path.exists("proof_manifest.json")
        or os.path.exists("bounds_manifest.json")
        or os.path.exists("lean4-proofs")
    ):
        if os.path.exists(os.path.join(script_dir, "proof_manifest.json")):
            os.chdir(script_dir)
    cli_exc: cli_util.CLIInputError | None = None
    try:
        generate_manifest(check=args.check, json_mode=args.json)
    except cli_util.CLIInputError as exc:
        cli_exc = exc
    except subprocess.CalledProcessError as exc:
        cmd_str = _format_cli_command(exc.cmd)
        detail = f" ({exc.stderr.strip()})" if getattr(exc, "stderr", None) else ""
        hint = (
            "Ensure Rust/Cargo and native dependencies (e.g. Z3 headers or 'nix develop') are installed, then retry."
            if "cargo" in cmd_str
            else "Inspect the failing toolchain command output above and verify your build environment."
        )
        cli_exc = cli_util.CLIInputError(
            f"ERROR: Toolchain command failed with exit code {exc.returncode}: {cmd_str}{detail}",
            hint=hint,
            error_code="toolchain_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
        cli_exc.__cause__ = exc
    except FileNotFoundError as exc:
        missing = exc.filename or str(exc)
        cli_exc = cli_util.CLIInputError(
            f"ERROR: Required file or executable not found: {missing}",
            hint="Verify required toolchain binaries (cargo, lake, lean) and workspace manifests exist in your environment.",
            error_code="toolchain_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
        cli_exc.__cause__ = exc
    except RuntimeError as exc:
        cli_exc = cli_util.CLIInputError(
            f"ERROR: {exc}",
            hint="Ensure verification-lib and verification_cli build cleanly (e.g. 'make -C ualbf-project verification-lib') and retry.",
            error_code="toolchain_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
        cli_exc.__cause__ = exc
    except ValueError as exc:
        cli_exc = cli_util.CLIInputError(
            f"ERROR: {exc}",
            hint="Check environment variables (against env_manifest.json) and workspace manifest or report inputs.",
            error_code="config_error",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
        cli_exc.__cause__ = exc

    if cli_exc is not None:
        if args.json:
            payload = _build_audit_json_payload(
                check_mode=args.check,
                exit_code=cli_exc.exit_code,
                theorem_count=None,
                verified_logic_hash=None,
                verified_extension_hash=None,
                failure_categories={cli_exc.error_code: [cli_exc.message]},
                message=cli_exc.message,
                hint=cli_exc.hint,
            )
            cli_util.emit_json_result(payload)
            return cli_exc.exit_code
        raise cli_exc

    return 0


def main(argv=None):
    args = parse_args(argv)
    cli_util.run_cli(
        lambda: _run_audit_cli(argv, parsed_args=args),
        json_mode=args.json,
        tool="auditor",
    )


if __name__ == "__main__":
    main()
