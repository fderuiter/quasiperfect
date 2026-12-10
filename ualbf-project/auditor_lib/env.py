"""Environment helpers, Lean checks, verification_lib staging, and manifest diff utilities."""

import contextlib
import difflib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator, Mapping, Sequence

import cert_util
import cli_util
import env_util
import hash_util
import lean_util
from auditor_lib import resolve_auditor_attr

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

CORE_THEOREMS = cert_util.CORE_THEOREMS
CONJECTURAL_THEOREMS = getattr(cert_util, "CONJECTURAL_THEOREMS", [])
ALLOWED_AXIOMS = cert_util.ALLOWED_AXIOMS

TOP_LEVEL_MANIFESTS = (
    "env_manifest.json",
    "env_manifest.schema.json",
    "docs_manifest.json",
    "README.md",
    "AGENTS.md",
    "CONTRIBUTING.md",
    "SECURITY.md",
    "LICENSE",
)

GHOST_PRUNING_BINDINGS = {
    "ruleA_safe": "UALBF.Engine.ruleA_safe",
    "ruleB_safe": "UALBF.Engine.ruleB_exclusion_safe",
    "ruleA_pruning": "UALBF.Engine.ruleA_safe",
    "ruleB_pruning": "UALBF.Engine.ruleB_exclusion_safe",
    "check_starvation_kill": "UALBF.QPN.AbundancyBound.abundancy_starvation",
    "check_abundancy_overflow": "UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
    "check_cdg_forced_kill": "UALBF.Engine.CyclotomicGraph.zsigmondy_forced_exclusion",
    "lean_abundancy_starvation_theorem": "UALBF.QPN.AbundancyBound.lean_abundancy_starvation_theorem",
    "verify_starvation_pruning": "UALBF.QPN.AbundancyBound.verify_starvation_pruning",
    "is_starved": "UALBF.QPN.AbundancyBound.is_starved_bound",
    "is_cdg_forced_pruned": "UALBF.Engine.CyclotomicGraph.prefix_collision_refutes_qpn",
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
    "zsigmondy_preconditions_satisfied": "UALBF.Engine.CyclotomicGraph.zsigmondy_odd_prime_preconditions",
    "proof_verify_zsigmondy_preconditions": "UALBF.Engine.CyclotomicGraph.zsigmondy_odd_prime_preconditions",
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


def get_repo_root() -> str:
    if (
        env_util.get_env_var("UALBF_IN_STAGING_WORKSPACE")
        or os.path.exists("proof_manifest.json")
        or os.path.exists("bounds_manifest.json")
        or os.path.exists("lean4-proofs")
    ):
        return os.getcwd()
    return _PROJECT_ROOT


def theorem_checksum(
    name: str, rel_file: str, status: str, repo_root: str | None = None
) -> str:
    if repo_root is not None:
        base_dir = os.path.abspath(repo_root)
    else:
        repo_root_fn = resolve_auditor_attr("get_repo_root", get_repo_root)
        base_dir = repo_root_fn()
    file_path = os.path.join(base_dir, "lean4-proofs", rel_file)
    if os.path.exists(file_path):
        return hash_util.hash_file_bounded(file_path)
    return hash_util.hash_theorem_metadata(name, rel_file, status)


def walk_dir(top: str) -> Iterator[tuple[str, list[str], list[str]]]:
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
def offline_lake_manifest(cwd: str) -> Iterator[None]:
    manifest_path = os.path.join(cwd, "lake-manifest.json")
    lakefile_path = os.path.join(cwd, "lakefile.lean")

    manifest_bak = None
    lakefile_bak = None

    past = lean_util.get_lake_artifact_past_mtime(cwd, walk_dir)

    try:
        if os.path.exists(manifest_path):
            try:
                with open(manifest_path, encoding="utf-8") as f:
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
                with open(lakefile_path, encoding="utf-8") as f:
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


def check_lean_environment() -> bool:
    if env_util.get_env_var("MOCK_LEAN"):
        raise cli_util.CLIInputError(
            "Fatal Error: MOCK_LEAN is forbidden. Real Lean 4 compiler verification is mandatory.",
            hint="Unset MOCK_LEAN and run with a real Lean 4 toolchain.",
            error_code="config_error",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    lean_sysroot = env_util.get_env_var("LEAN_SYSROOT")
    lean_found = False

    if lean_sysroot and lean_sysroot != "DUMMY":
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
            with contextlib.suppress(OSError):
                os.unlink(tmp_path)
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

    with open(host_manifest_path, encoding="utf-8") as host_f:
        host_text = host_f.read()
    with open(staging_manifest_path, encoding="utf-8") as staging_f:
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


def _find_compiled_verification_lib(search_dirs: Sequence[str]) -> str | None:
    for d in search_dirs:
        for fname in ("libverification_lib.so", "libverification_lib.dylib"):
            candidate = os.path.join(d, fname)
            if os.path.isfile(candidate):
                return candidate
    return None


def ensure_verification_lib(repo_root: str | None = None) -> None:
    if repo_root is not None:
        repo_root = os.path.abspath(repo_root)
    else:
        repo_root = resolve_auditor_attr("get_repo_root", get_repo_root)()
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
                            with contextlib.suppress(Exception):
                                shutil.copy2(src_f, dst_f)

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


def fetch_proofwidgets_assets(
    cwd: str | None = None,
    env: Mapping[str, str] | None = None,
    repo_root: str | None = None,
) -> None:
    if repo_root is not None:
        repo_root = os.path.abspath(repo_root)
    else:
        repo_root = resolve_auditor_attr("get_repo_root", get_repo_root)()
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


def _find_root_file(host_dir: str, name: str) -> str:
    """Locate a repo-root file next to or above host_dir, falling back to this
    script's own checkout when host_dir is outside the repository."""
    candidates = [
        os.path.join(host_dir, "..", name),
        os.path.join(host_dir, name),
        os.path.join(_PROJECT_ROOT, "..", name),
        os.path.join(_PROJECT_ROOT, name),
    ]
    for candidate in candidates:
        if os.path.exists(candidate):
            return os.path.abspath(candidate)
    return os.path.abspath(candidates[0])
