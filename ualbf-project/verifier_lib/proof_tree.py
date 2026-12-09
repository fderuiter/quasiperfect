"""Lean 4 compiled proof-tree validator discovery and execution."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import sysconfig
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from typing import Any

import cli_util
from verifier_lib import resolve_verify_cert_attr

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def find_lean_validator(base_dir: str | None = None) -> str | None:
    """Locate the compiled Lean 4 validator executable.

    Resolution order:
    1. Local Lake build output under `base_dir` or its parent directory.
    2. Explicit `UALBF_VALIDATOR_BIN` environment variable (fails closed if set
       to a non-existent or non-executable path).
    3. `validator` executable on `PATH`.
    """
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

    env_bin = os.environ.get("UALBF_VALIDATOR_BIN", "").strip()
    if env_bin:
        if os.path.isfile(env_bin) and os.access(env_bin, os.X_OK):
            return env_bin
        return None

    path_bin = shutil.which("validator")
    if path_bin and os.path.isfile(path_bin) and os.access(path_bin, os.X_OK):
        return path_bin

    return None


def _build_validator_env(base_dir: str) -> dict[str, str]:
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


def _sha256_file(path: str) -> str:
    """Compute the lowercase hex SHA-256 digest of a file."""
    hasher = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            hasher.update(chunk)
    return hasher.hexdigest()


def _is_safe_relative_bundle_path(rel_path: str) -> bool:
    if not isinstance(rel_path, str) or not rel_path:
        return False
    if rel_path.startswith("/") or rel_path.startswith("\\"):
        return False
    parts = rel_path.split("/")
    return all(seg and seg != ".." for seg in parts)


def _write_json_atomic(path: str, payload: dict) -> None:
    parent = os.path.dirname(os.path.abspath(path))
    os.makedirs(parent, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(prefix=".ckpt.", suffix=".tmp", dir=parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            json.dump(payload, handle, indent=2, sort_keys=True)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp_path, path)
    except Exception:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
        raise


def _load_bundle_checkpoint(
    checkpoint_path: str, manifest_sha256: str, root_sha256: str
) -> dict[str, str]:
    if not os.path.isfile(checkpoint_path):
        return {}
    try:
        with open(checkpoint_path, encoding="utf-8") as handle:
            data = json.load(handle)
    except (OSError, json.JSONDecodeError):
        return {}
    if not isinstance(data, dict):
        return {}
    if (
        data.get("manifest_sha256") != manifest_sha256
        or data.get("root_sha256") != root_sha256
    ):
        return {}
    verified = data.get("verified_shards")
    if not isinstance(verified, dict):
        return {}
    return {
        str(k): str(v)
        for k, v in verified.items()
        if isinstance(k, str) and isinstance(v, str)
    }


def _resolve_validator_binary(validator_bin: str | None = None) -> tuple[str, str]:
    base_dir = _PROJECT_ROOT
    find_fn = resolve_verify_cert_attr("find_lean_validator", find_lean_validator)
    validator_path = validator_bin or find_fn(base_dir)
    if not validator_path or not os.path.isfile(validator_path):
        raise cli_util.CLIInputError(
            "ERROR: Compiled Lean 4 validator binary not found.",
            hint=(
                "Build it with: cd ualbf-project && make lean "
                "(or ./scripts/setup_lean_validator.sh), or set UALBF_VALIDATOR_BIN"
            ),
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
    return base_dir, validator_path


def _run_validator_cmd(
    cmd: list[str],
    env: dict[str, str],
    timeout: float | None,
    context_label: str,
) -> subprocess.CompletedProcess[str]:
    subproc_mod = resolve_verify_cert_attr("subprocess", subprocess)
    try:
        return subproc_mod.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Lean 4 proof-tree checker timed out after {timeout}s while verifying {context_label}.",
            error_code="proof_tree_timeout",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc
    except OSError as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to execute Lean 4 validator '{cmd[0]}': {exc}",
            error_code="proof_tree_exec_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc


def verify_proof_tree_file(
    proof_tree_path: str,
    validator_bin: str | None = None,
    timeout: float | None = 300,
) -> bool:
    """
    Verify a standalone proof-tree certificate using the formally verified Lean 4
    `validator --proof-tree` checker (`UALBF.Certificate.Checker.checkCert` /
    `UALBF.Certificate.Soundness.checkCert_sound`).
    """
    print("\n--- Verifying Proof-Tree Certificate (Lean 4 Checker) ---")
    if timeout is not None and (isinstance(timeout, bool) or not (timeout > 0)):
        raise cli_util.CLIInputError(
            f"ERROR: --proof-tree-timeout must be > 0, got {timeout}.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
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

    base_dir, validator_path = _resolve_validator_binary(validator_bin)
    env = _build_validator_env(base_dir)
    proc = _run_validator_cmd(
        [validator_path, "--proof-tree", proof_tree_path],
        env=env,
        timeout=timeout,
        context_label=f"'{proof_tree_path}'",
    )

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


def verify_proof_tree_bundle(
    bundle_path: str,
    validator_bin: str | None = None,
    workers: int | None = None,
    checkpoint_path: str | None = None,
    timeout: float | None = None,
) -> dict[str, Any]:
    """
    Verify a sharded proof-tree certificate bundle in parallel using the formally
    verified Lean 4 validator (`--proof-tree-skeleton` + parallel `--proof-tree-shard`),
    with optional atomic resumable checkpointing keyed by `(manifest_sha256, root_sha256)`.
    """
    print("\n--- Verifying Sharded Proof-Tree Bundle (Lean 4 Checker) ---")
    if not bundle_path or not os.path.exists(bundle_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree bundle path '{bundle_path}' not found."
        )
    if os.path.isdir(bundle_path):
        manifest_path = os.path.join(bundle_path, "bundle_manifest.json")
    else:
        manifest_path = bundle_path
    if not os.path.isfile(manifest_path):
        raise cli_util.CLIInputError(
            f"ERROR: Bundle manifest file '{manifest_path}' not found."
        )

    if workers is not None and workers < 1:
        raise cli_util.CLIInputError(
            f"ERROR: --workers must be >= 1, got {workers}.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if timeout is not None and timeout <= 0:
        raise cli_util.CLIInputError(
            f"ERROR: --proof-tree-timeout must be > 0, got {timeout}.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    effective_workers = workers if workers is not None else max(1, os.cpu_count() or 1)

    try:
        manifest_sha256 = _sha256_file(manifest_path)
        with open(manifest_path, encoding="utf-8") as handle:
            manifest = json.load(handle)
    except (OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to read bundle manifest '{manifest_path}': {exc}",
            error_code="proof_tree_bundle_invalid_manifest",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        ) from exc

    if not isinstance(manifest, dict):
        raise cli_util.CLIInputError(
            f"ERROR: Bundle manifest '{manifest_path}' must be a JSON object.",
            error_code="proof_tree_bundle_invalid_manifest",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    for req_key in ("bound", "root_file", "root_sha256", "shards"):
        if req_key not in manifest:
            raise cli_util.CLIInputError(
                f"ERROR: Bundle manifest '{manifest_path}' missing required field '{req_key}'.",
                error_code="proof_tree_bundle_invalid_manifest",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )

    root_file = manifest["root_file"]
    root_sha256 = manifest["root_sha256"]
    shards = manifest["shards"]
    if not isinstance(root_file, str) or not _is_safe_relative_bundle_path(root_file):
        raise cli_util.CLIInputError(
            f"ERROR: Unsafe or invalid 'root_file' in bundle manifest '{manifest_path}'.",
            error_code="proof_tree_bundle_invalid_manifest",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if not isinstance(root_sha256, str) or not isinstance(shards, list):
        raise cli_util.CLIInputError(
            f"ERROR: Invalid 'root_sha256' or 'shards' field in bundle manifest '{manifest_path}'.",
            error_code="proof_tree_bundle_invalid_manifest",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    seen_ids: set[str] = set()
    for spec in shards:
        if not isinstance(spec, dict):
            raise cli_util.CLIInputError(
                f"ERROR: Non-object shard entry in bundle manifest '{manifest_path}'.",
                error_code="proof_tree_bundle_invalid_manifest",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        sid = spec.get("shard_id")
        sfile = spec.get("file")
        ssha = spec.get("sha256")
        if (
            not isinstance(sid, str)
            or not sid
            or not isinstance(sfile, str)
            or not _is_safe_relative_bundle_path(sfile)
            or not isinstance(ssha, str)
        ):
            raise cli_util.CLIInputError(
                f"ERROR: Malformed shard entry in bundle manifest '{manifest_path}'.",
                error_code="proof_tree_bundle_invalid_manifest",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        if sid in seen_ids:
            raise cli_util.CLIInputError(
                f"ERROR: Duplicate shard_id '{sid}' in bundle manifest '{manifest_path}'.",
                error_code="proof_tree_bundle_invalid_manifest",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        seen_ids.add(sid)

    base_dir, validator_path = _resolve_validator_binary(validator_bin)
    env = _build_validator_env(base_dir)

    # Step 1: Always verify root skeleton + root SHA-256 via Lean 4.
    skel_proc = _run_validator_cmd(
        [validator_path, "--proof-tree-skeleton", manifest_path],
        env=env,
        timeout=timeout,
        context_label=f"skeleton '{manifest_path}'",
    )
    if skel_proc.stdout:
        print(skel_proc.stdout.rstrip())
    if skel_proc.returncode != 0:
        if skel_proc.stderr:
            print(skel_proc.stderr.rstrip(), file=sys.stderr)
        raise cli_util.CLIInputError(
            f"ERROR: Lean 4 skeleton checker rejected '{manifest_path}' (exit code {skel_proc.returncode}).",
            error_code="proof_tree_skeleton_rejected",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )

    # Step 2: Load resumable checkpoint (keyed by manifest_sha256 + root_sha256)
    # and re-verify on-disk shard SHA-256 before skipping any checkpointed shard.
    bundle_dir = os.path.dirname(os.path.abspath(manifest_path))
    prior_verified = (
        _load_bundle_checkpoint(checkpoint_path, manifest_sha256, root_sha256)
        if checkpoint_path
        else {}
    )
    verified_shards: dict[str, str] = {}
    pending_specs: list[dict] = []
    resumed_count = 0

    for spec in shards:
        sid = spec["shard_id"]
        expected_sha = spec["sha256"]
        shard_disk_path = os.path.join(bundle_dir, spec["file"])
        if (
            prior_verified.get(sid) == expected_sha
            and os.path.isfile(shard_disk_path)
            and _sha256_file(shard_disk_path) == expected_sha
        ):
            verified_shards[sid] = expected_sha
            resumed_count += 1
        else:
            pending_specs.append(spec)

    if checkpoint_path and resumed_count > 0:
        print(
            f"Resuming sharded verification: {resumed_count}/{len(shards)} shard(s) already verified with matching on-disk SHA-256."
        )

    def _verify_one_shard(
        spec: dict,
    ) -> tuple[str, str, subprocess.CompletedProcess[str]]:
        sid = spec["shard_id"]
        proc = _run_validator_cmd(
            [validator_path, "--proof-tree-shard", manifest_path, sid],
            env=env,
            timeout=timeout,
            context_label=f"shard '{sid}' in '{manifest_path}'",
        )
        return sid, spec["sha256"], proc

    newly_verified_count = 0
    if pending_specs:
        pool_workers = min(effective_workers, len(pending_specs))
        with ThreadPoolExecutor(max_workers=pool_workers) as executor:
            futures = {
                executor.submit(_verify_one_shard, spec): spec for spec in pending_specs
            }
            for future in as_completed(futures):
                sid, expected_sha, proc = future.result()
                if proc.stdout:
                    print(proc.stdout.rstrip())
                if proc.returncode != 0:
                    if proc.stderr:
                        print(proc.stderr.rstrip(), file=sys.stderr)
                    raise cli_util.CLIInputError(
                        f"ERROR: Lean 4 shard checker rejected shard '{sid}' in '{manifest_path}' (exit code {proc.returncode}).",
                        error_code="proof_tree_shard_rejected",
                        exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
                    )
                verified_shards[sid] = expected_sha
                newly_verified_count += 1
                if checkpoint_path:
                    _write_json_atomic(
                        checkpoint_path,
                        {
                            "manifest_sha256": manifest_sha256,
                            "root_sha256": root_sha256,
                            "bound": str(manifest["bound"]),
                            "total_shards": len(shards),
                            "verified_shards": verified_shards,
                        },
                    )
    elif checkpoint_path:
        _write_json_atomic(
            checkpoint_path,
            {
                "manifest_sha256": manifest_sha256,
                "root_sha256": root_sha256,
                "bound": str(manifest["bound"]),
                "total_shards": len(shards),
                "verified_shards": verified_shards,
            },
        )

    print(
        f"✓ Sharded proof-tree bundle verified: no quasiperfect number exists for N ≤ {manifest['bound']} "
        f"({len(shards)} shard(s), {newly_verified_count} newly checked, {resumed_count} resumed)."
    )
    return {
        "manifest_path": manifest_path,
        "manifest_sha256": manifest_sha256,
        "bound": str(manifest["bound"]),
        "root_file": root_file,
        "root_sha256": root_sha256,
        "total_shards": len(shards),
        "verified_shards": len(verified_shards),
        "resumed_shards": resumed_count,
        "newly_verified_shards": newly_verified_count,
        "workers": effective_workers,
        "checkpoint_path": checkpoint_path,
    }


def _verify_combined_proof_tree(
    args: argparse.Namespace,
    summary: dict[str, Any],
    *,
    embedded_proof_tree_path: str | None = None,
) -> None:
    """Run optional proof-tree or proof-tree-bundle verification for combined --cert runs."""
    cli_proof_tree = getattr(args, "proof_tree", None)
    cli_bundle = getattr(args, "proof_tree_bundle", None)
    timeout = getattr(args, "proof_tree_timeout", None)
    validator_bin = getattr(args, "validator_bin", None)
    workers = getattr(args, "workers", None)
    checkpoint = getattr(args, "checkpoint", None)

    if cli_proof_tree and cli_bundle:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree and --proof-tree-bundle are mutually exclusive.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if cli_bundle and embedded_proof_tree_path:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree-bundle cannot be combined with a certificate that embeds 'proof_tree_path'.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    if cli_bundle:
        verify_proof_tree_bundle_fn = resolve_verify_cert_attr(
            "verify_proof_tree_bundle", verify_proof_tree_bundle
        )
        summary["proof_tree_bundle_path"] = cli_bundle
        bundle_summary = verify_proof_tree_bundle_fn(
            cli_bundle,
            validator_bin=validator_bin,
            workers=workers,
            checkpoint_path=checkpoint,
            timeout=timeout,
        )
        if isinstance(bundle_summary, dict):
            summary["bundle"] = bundle_summary
        return

    proof_tree_path = cli_proof_tree or embedded_proof_tree_path
    if proof_tree_path:
        verify_proof_tree_fn = resolve_verify_cert_attr(
            "verify_proof_tree_file", verify_proof_tree_file
        )
        summary["proof_tree_path"] = proof_tree_path
        if timeout is not None:
            verify_proof_tree_fn(
                proof_tree_path,
                validator_bin=validator_bin,
                timeout=timeout,
            )
        else:
            verify_proof_tree_fn(proof_tree_path, validator_bin=validator_bin)
