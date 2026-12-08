"""Lean 4 compiled proof-tree validator discovery and execution."""

import contextlib
import hashlib
import json
import os
import subprocess
import sys
import sysconfig
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed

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


def _sha256_file(path):
    """Compute lowercase hexadecimal SHA-256 digest of a file."""
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _resolve_bundle_manifest_path(bundle_path):
    """Resolve a bundle directory or manifest file path to (bundle_dir, manifest_path)."""
    if not os.path.exists(bundle_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree bundle path '{bundle_path}' not found."
        )
    if os.path.isdir(bundle_path):
        manifest_path = os.path.join(bundle_path, "bundle_manifest.json")
        if not os.path.isfile(manifest_path):
            raise cli_util.CLIInputError(
                f"ERROR: Proof-tree bundle directory '{bundle_path}' does not contain 'bundle_manifest.json'."
            )
        return bundle_path, manifest_path
    if not os.path.isfile(bundle_path):
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree bundle path '{bundle_path}' is neither a regular file nor a directory."
        )
    return os.path.dirname(os.path.abspath(bundle_path)), bundle_path


def _load_checkpoint(checkpoint_path, manifest_sha256, root_sha256, bound):
    """Load an existing checkpoint if it matches the current bundle manifest and root."""
    fresh = {
        "manifest_sha256": manifest_sha256,
        "root_sha256": root_sha256,
        "bound": str(bound),
        "skeleton_verified": False,
        "verified_shards": {},
    }
    if not checkpoint_path or not os.path.exists(checkpoint_path):
        return fresh
    try:
        with open(checkpoint_path, encoding="utf-8") as handle:
            data = json.load(handle)
    except (OSError, json.JSONDecodeError) as exc:
        print(
            f"Notice: Ignoring unreadable checkpoint '{checkpoint_path}' ({exc}); starting fresh."
        )
        return fresh

    if (
        not isinstance(data, dict)
        or data.get("manifest_sha256") != manifest_sha256
        or data.get("root_sha256") != root_sha256
    ):
        print(
            f"Notice: Checkpoint '{checkpoint_path}' does not match current bundle digest; starting fresh."
        )
        return fresh

    verified_shards = data.get("verified_shards")
    if not isinstance(verified_shards, dict):
        verified_shards = {}
    return {
        "manifest_sha256": manifest_sha256,
        "root_sha256": root_sha256,
        "bound": str(bound),
        "skeleton_verified": bool(data.get("skeleton_verified", False)),
        "verified_shards": {
            str(k): str(v) for k, v in verified_shards.items() if isinstance(k, str)
        },
    }


def _save_checkpoint_atomic(checkpoint_path, state):
    """Atomically persist checkpoint state to disk."""
    if not checkpoint_path:
        return
    parent = os.path.dirname(os.path.abspath(checkpoint_path))
    if parent:
        os.makedirs(parent, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(
        prefix=".ualbf_ckpt_", suffix=".tmp", dir=parent or "."
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            json.dump(state, handle, indent=2, sort_keys=True)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp_path, checkpoint_path)
    except BaseException:
        with contextlib.suppress(OSError):
            os.unlink(tmp_path)
        raise


def _run_validator_cmd(subproc_mod, cmd, env, timeout, label):
    """Run a Lean 4 validator command and translate failures to CLIInputError."""
    try:
        proc = subproc_mod.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Lean 4 proof-tree checker timed out after {timeout}s while verifying {label}.",
            error_code="proof_tree_timeout",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc
    except OSError as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to execute Lean 4 validator '{cmd[0]}': {exc}",
            error_code="proof_tree_exec_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc

    if proc.returncode != 0:
        if proc.stderr:
            print(proc.stderr.rstrip(), file=sys.stderr)
        raise cli_util.CLIInputError(
            f"ERROR: Lean 4 proof-tree checker rejected {label} (exit code {proc.returncode}).",
            error_code="proof_tree_rejected",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
    return proc.stdout.rstrip() if proc.stdout else ""


def verify_proof_tree_bundle(
    bundle_path,
    validator_bin=None,
    workers=None,
    checkpoint_path=None,
    timeout=None,
):
    """
    Verify a sharded proof-tree certificate bundle using the formally verified
    Lean 4 validator (`UALBF.Certificate.Checker.checkShardedCert` /
    `UALBF.Certificate.Soundness.checkShardedCert_sound`).

    Runs the root skeleton check and then verifies every shard in parallel across
    `workers` worker processes (defaulting to CPU count). Unlike single-file
    `verify_proof_tree_file`, bundle verification defaults to `timeout=None`
    (no 300s cap) and supports resumable checkpoint logs keyed by
    `(manifest_sha256, root_sha256)`.
    """
    print("\n--- Verifying Sharded Proof-Tree Bundle (Lean 4 Checker) ---")
    bundle_dir, manifest_path = _resolve_bundle_manifest_path(bundle_path)

    if workers is None:
        workers = max(1, os.cpu_count() or 1)
    if not isinstance(workers, int) or workers < 1:
        raise cli_util.CLIInputError(
            f"ERROR: --workers must be a positive integer, got {workers!r}."
        )

    if timeout is not None and timeout <= 0:
        timeout = None

    try:
        with open(manifest_path, encoding="utf-8") as handle:
            manifest = json.load(handle)
    except (OSError, json.JSONDecodeError) as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to parse bundle manifest '{manifest_path}': {exc}"
        ) from exc

    if not isinstance(manifest, dict):
        raise cli_util.CLIInputError(
            f"ERROR: Bundle manifest '{manifest_path}' must be a JSON object."
        )

    for required_key in ("bound", "root_file", "root_sha256", "shards"):
        if required_key not in manifest:
            raise cli_util.CLIInputError(
                f"ERROR: Bundle manifest '{manifest_path}' is missing required key '{required_key}'."
            )

    shards = manifest["shards"]
    if not isinstance(shards, list):
        raise cli_util.CLIInputError(
            f"ERROR: Bundle manifest '{manifest_path}' field 'shards' must be a list."
        )

    seen_ids = set()
    for idx, spec in enumerate(shards):
        if not isinstance(spec, dict):
            raise cli_util.CLIInputError(
                f"ERROR: Bundle manifest '{manifest_path}' shard entry #{idx} must be an object."
            )
        for field in ("shard_id", "file", "sha256"):
            if field not in spec or not isinstance(spec[field], str) or not spec[field]:
                raise cli_util.CLIInputError(
                    f"ERROR: Bundle manifest '{manifest_path}' shard entry #{idx} missing valid '{field}'."
                )
        if spec["shard_id"] in seen_ids:
            raise cli_util.CLIInputError(
                f"ERROR: Bundle manifest '{manifest_path}' contains duplicate shard_id '{spec['shard_id']}'."
            )
        seen_ids.add(spec["shard_id"])

    root_path = os.path.join(bundle_dir, manifest["root_file"])
    if not os.path.isfile(root_path):
        raise cli_util.CLIInputError(
            f"ERROR: Bundle root skeleton file '{root_path}' not found."
        )

    base_dir = _PROJECT_ROOT
    find_fn = resolve_verify_cert_attr("find_lean_validator", find_lean_validator)
    validator_path = validator_bin or find_fn(base_dir)
    if not validator_path or not os.path.isfile(validator_path):
        raise cli_util.CLIInputError(
            "ERROR: Compiled Lean 4 validator binary not found.",
            hint="Build it with: cd ualbf-project && make lean",
        )

    manifest_sha256 = _sha256_file(manifest_path)
    root_sha256 = str(manifest["root_sha256"])
    bound = str(manifest["bound"])
    checkpoint_state = _load_checkpoint(
        checkpoint_path, manifest_sha256, root_sha256, bound
    )
    ckpt_lock = threading.Lock()

    env = _build_validator_env(base_dir)
    subproc_mod = resolve_verify_cert_attr("subprocess", subprocess)

    if checkpoint_state["skeleton_verified"]:
        print("Root skeleton already verified in checkpoint; skipping.")
    else:
        out = _run_validator_cmd(
            subproc_mod,
            [validator_path, "--proof-tree-skeleton", manifest_path, root_path],
            env,
            timeout,
            f"root skeleton '{root_path}'",
        )
        if out:
            print(out)
        with ckpt_lock:
            checkpoint_state["skeleton_verified"] = True
            _save_checkpoint_atomic(checkpoint_path, checkpoint_state)

    pending_shards = []
    skipped_shards = 0
    for spec in shards:
        sid = spec["shard_id"]
        expected_sha = spec["sha256"]
        if checkpoint_state["verified_shards"].get(sid) == expected_sha:
            skipped_shards += 1
        else:
            pending_shards.append(spec)

    if skipped_shards:
        print(
            f"Resuming from checkpoint: {skipped_shards}/{len(shards)} shard(s) already verified."
        )

    def _verify_one_shard(spec):
        sid = spec["shard_id"]
        shard_path = os.path.join(bundle_dir, spec["file"])
        if not os.path.isfile(shard_path):
            raise cli_util.CLIInputError(
                f"ERROR: Bundle shard file '{shard_path}' (shard_id='{sid}') not found.",
                error_code="proof_tree_rejected",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )
        _run_validator_cmd(
            subproc_mod,
            [validator_path, "--proof-tree-shard", manifest_path, sid, shard_path],
            env,
            timeout,
            f"shard '{sid}' ('{shard_path}')",
        )
        return sid, spec["sha256"]

    verified_now = 0
    if pending_shards:
        max_workers = min(workers, len(pending_shards))
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            future_map = {
                pool.submit(_verify_one_shard, spec): spec for spec in pending_shards
            }
            try:
                for future in as_completed(future_map):
                    sid, sha = future.result()
                    verified_now += 1
                    with ckpt_lock:
                        checkpoint_state["verified_shards"][sid] = sha
                        _save_checkpoint_atomic(checkpoint_path, checkpoint_state)
            except BaseException:
                for pending_future in future_map:
                    pending_future.cancel()
                raise

    print(
        f"✓ Sharded proof-tree bundle verified ({len(shards)} shard(s), "
        f"{verified_now} checked, {skipped_shards} resumed, workers={workers}): "
        f"no quasiperfect number exists for N ≤ {bound}."
    )
    return {
        "bound": bound,
        "total_shards": len(shards),
        "verified_shards": verified_now,
        "skipped_shards": skipped_shards,
        "workers": workers,
        "manifest_sha256": manifest_sha256,
        "root_sha256": root_sha256,
    }
