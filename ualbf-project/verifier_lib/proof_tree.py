"""Lean 4 compiled proof-tree validator discovery and execution."""

import os
import subprocess
import sys
import sysconfig

import cli_util

from verifier_lib import resolve_verify_cert_attr

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def find_lean_validator(base_dir=None):
    """Locate the compiled Lean 4 validator executable."""
    if base_dir is None:
        base_dir = _PROJECT_ROOT
    candidates = [
        os.path.join(base_dir, "lean4-proofs", ".lake", "build", "bin", "validator"),
        os.path.join(
            os.path.dirname(base_dir),
            "lean4-proofs",
            ".lake",
            "build",
            "bin",
            "validator",
        ),
    ]
    for candidate in candidates:
        if os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return None


def _build_validator_env(base_dir):
    """Build subprocess environment so the compiled Lean validator resolves shared libs."""
    env = os.environ.copy()
    lib_dirs = [
        os.path.join(base_dir, "target", "release"),
        os.path.join(base_dir, "target", "debug"),
        os.path.join(base_dir, "verification-lib", "target", "release"),
        base_dir,
    ]
    existing_dirs = [d for d in lib_dirs if os.path.isdir(d)]
    lib_var = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
    prev = env.get(lib_var, "")
    env[lib_var] = ":".join(existing_dirs + ([prev] if prev else []))

    if sys.platform.startswith("linux"):
        search_dirs = [
            d
            for d in (
                sysconfig.get_config_var("LIBDIR"),
                sysconfig.get_config_var("LIBPL"),
            )
            if d
        ]
        lib_names = [
            n
            for n in (
                sysconfig.get_config_var("INSTSONAME"),
                sysconfig.get_config_var("LDLIBRARY"),
            )
            if n
        ]
        libpython = None
        for d in search_dirs:
            for name in lib_names:
                candidate = os.path.join(d, name)
                if os.path.isfile(candidate):
                    libpython = candidate
                    break
            if libpython:
                break
        if libpython:
            prev_preload = env.get("LD_PRELOAD", "")
            if libpython not in prev_preload.split(":"):
                env["LD_PRELOAD"] = (
                    f"{libpython}:{prev_preload}" if prev_preload else libpython
                )
    return env


def verify_proof_tree_file(proof_tree_path, validator_bin=None, timeout=300):
    """
    Verify a standalone proof-tree certificate using the formally verified Lean 4
    `validator --proof-tree` checker (`UALBF.Certificate.Checker.checkCert` /
    `UALBF.Certificate.Soundness.checkCert_sound`).
    """
    print("\n--- Verifying Proof-Tree Certificate (Lean 4 Checker) ---")
    if not os.path.exists(proof_tree_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree certificate file '{proof_tree_path}' not found."
        )
    if os.path.isdir(proof_tree_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree certificate path '{proof_tree_path}' is a directory, not a file."
        )
    if not os.path.isfile(proof_tree_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree certificate path '{proof_tree_path}' is not a regular file."
        )

    base_dir = _PROJECT_ROOT
    find_fn = resolve_verify_cert_attr("find_lean_validator", find_lean_validator)
    validator_path = validator_bin or find_fn(base_dir)
    if not validator_path or not os.path.isfile(validator_path):
        raise cli_util.CLIInputError(
            "ERROR: Compiled Lean 4 validator binary not found.",
            hint="Build it with: cd ualbf-project && make lean",
        )

    env = _build_validator_env(base_dir)
    subproc_mod = resolve_verify_cert_attr("subprocess", subprocess)
    try:
        proc = subproc_mod.run(
            [validator_path, "--proof-tree", proof_tree_path],
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Lean 4 proof-tree checker timed out after {timeout}s while verifying '{proof_tree_path}'.",
            error_code="proof_tree_timeout",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc
    except OSError as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to execute Lean 4 validator '{validator_path}': {exc}",
            error_code="proof_tree_exec_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc

    if proc.stdout:
        print(proc.stdout.rstrip())
    if proc.returncode != 0:
        if proc.stderr:
            print(proc.stderr.rstrip(), file=sys.stderr)
        raise cli_util.CLIInputError(
            f"ERROR: Lean 4 proof-tree checker rejected '{proof_tree_path}' (exit code {proc.returncode}).",
            error_code="proof_tree_rejected",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
    return True
