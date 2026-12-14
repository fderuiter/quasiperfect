"""Lean 4 compiled proof-tree validator discovery and execution."""

import argparse
import contextlib
import hashlib
import json
import os
import queue
import re
import select
import shutil
import subprocess
import sys
import sysconfig
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from typing import Any

import cli_util
from verifier_lib import resolve_verify_cert_attr

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_CHECKPOINT_FSYNC_BATCH_SIZE = 64
_CHECKPOINT_FSYNC_INTERVAL_SEC = 1.0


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
        os.path.join(os.path.dirname(base_dir), ".lake", "build", "bin", "validator"),
        os.path.join(base_dir, ".lake", "build", "bin", "validator"),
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


def _checkpoint_journal_path(checkpoint_path: str) -> str:
    return f"{checkpoint_path}.journal"


def _replay_ndjson_journal(
    path: str,
    manifest_sha256: str,
    root_sha256: str,
    verified: dict[str, str],
) -> None:
    """Replay complete, newline-terminated NDJSON journal records matching
    `(manifest_sha256, root_sha256)`. Partial/unterminated or malformed lines
    are silently ignored so crash recovery never trusts torn writes."""
    try:
        with open(path, encoding="utf-8") as handle:
            header_matches = False
            for raw_line in handle:
                if not raw_line.endswith("\n"):
                    continue
                stripped = raw_line.strip()
                if not stripped:
                    continue
                try:
                    entry = json.loads(stripped)
                except json.JSONDecodeError:
                    continue
                if not isinstance(entry, dict):
                    continue
                rec_type = entry.get("type")
                if rec_type == "header":
                    header_matches = (
                        entry.get("manifest_sha256") == manifest_sha256
                        and entry.get("root_sha256") == root_sha256
                    )
                elif header_matches and rec_type == "shard":
                    sid = entry.get("shard_id")
                    sha = entry.get("sha256")
                    if isinstance(sid, str) and isinstance(sha, str):
                        verified[sid] = sha
    except (OSError, UnicodeDecodeError):
        return


def _load_bundle_checkpoint(
    checkpoint_path: str, manifest_sha256: str, root_sha256: str
) -> dict[str, str]:
    verified: dict[str, str] = {}
    if os.path.isfile(checkpoint_path):
        try:
            with open(checkpoint_path, encoding="utf-8") as handle:
                data = json.load(handle)
        except json.JSONDecodeError:
            _replay_ndjson_journal(
                checkpoint_path, manifest_sha256, root_sha256, verified
            )
        except (OSError, UnicodeDecodeError):
            data = None
        else:
            if (
                isinstance(data, dict)
                and data.get("manifest_sha256") == manifest_sha256
                and data.get("root_sha256") == root_sha256
                and isinstance(data.get("verified_shards"), dict)
            ):
                for k, v in data["verified_shards"].items():
                    if isinstance(k, str) and isinstance(v, str):
                        verified[k] = v

    journal_path = _checkpoint_journal_path(checkpoint_path)
    if os.path.isfile(journal_path):
        _replay_ndjson_journal(journal_path, manifest_sha256, root_sha256, verified)
    return verified


class _CheckpointJournal:
    """Append-only NDJSON checkpoint journal with batched `os.fsync` and final
    atomic compaction into the target checkpoint path."""

    def __init__(
        self,
        checkpoint_path: str,
        manifest_sha256: str,
        root_sha256: str,
        bound: str,
        total_shards: int,
        batch_size: int = _CHECKPOINT_FSYNC_BATCH_SIZE,
        fsync_interval_sec: float = _CHECKPOINT_FSYNC_INTERVAL_SEC,
    ) -> None:
        self.checkpoint_path = checkpoint_path
        self.journal_path = _checkpoint_journal_path(checkpoint_path)
        self.batch_size = max(1, batch_size)
        self.fsync_interval_sec = fsync_interval_sec
        self._unflushed = 0
        self._last_fsync = time.monotonic()

        parent = os.path.dirname(os.path.abspath(self.journal_path))
        os.makedirs(parent, exist_ok=True)
        self._stack = contextlib.ExitStack()
        fd = os.open(
            self.journal_path,
            os.O_WRONLY | os.O_CREAT | os.O_APPEND,
            0o644,
        )
        self._handle: Any = self._stack.enter_context(
            os.fdopen(fd, "w", encoding="utf-8")
        )
        header = {
            "type": "header",
            "manifest_sha256": manifest_sha256,
            "root_sha256": root_sha256,
            "bound": bound,
            "total_shards": total_shards,
        }
        self._handle.write(json.dumps(header, separators=(",", ":")) + "\n")
        self._unflushed += 1

    def record_shard(self, shard_id: str, sha256: str) -> None:
        if self._handle is None:
            return
        line = (
            json.dumps(
                {"type": "shard", "shard_id": shard_id, "sha256": sha256},
                separators=(",", ":"),
            )
            + "\n"
        )
        self._handle.write(line)
        self._unflushed += 1
        now = time.monotonic()
        if (
            self._unflushed >= self.batch_size
            or (now - self._last_fsync) >= self.fsync_interval_sec
        ):
            self.sync()

    def sync(self) -> None:
        if self._handle is None:
            return
        self._handle.flush()
        os.fsync(self._handle.fileno())
        self._unflushed = 0
        self._last_fsync = time.monotonic()

    def close(self) -> None:
        if self._handle is None:
            return
        try:
            if self._unflushed > 0:
                self.sync()
        finally:
            self._stack.close()
            self._handle = None

    def compact_and_remove(self, payload: dict[str, Any]) -> None:
        self.close()
        _write_json_atomic(self.checkpoint_path, payload)
        with contextlib.suppress(FileNotFoundError):
            os.unlink(self.journal_path)


def _read_line_bytes_with_timeout(stream: Any, timeout: float | None) -> bytes | None:
    """Read a single newline-terminated line from an unbuffered binary stream.
    Returns `None` on timeout, `b""` on EOF."""
    if timeout is None:
        return bytes(stream.readline())
    deadline = time.monotonic() + timeout
    buf = bytearray()
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return None
        ready, _, _ = select.select([stream], [], [], remaining)
        if not ready:
            return None
        chunk = stream.read(1)
        if not chunk:
            return bytes(buf)
        buf.extend(chunk)
        if chunk == b"\n":
            return bytes(buf)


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


_PROOF_TREE_BOUND_RE = re.compile(r"N\s*(?:≤|<=)\s*(\d+)")
_PROOF_TREE_SHA_RE = re.compile(r"sha256=([0-9a-fA-F]{64})")


def _parse_non_negative_int(
    value: Any,
    label: str,
    *,
    error_code: str,
    exit_code: int,
) -> int:
    """Parse a non-negative integer from an int or decimal string, rejecting bools."""
    if isinstance(value, bool):
        raise cli_util.CLIInputError(
            f"ERROR: Invalid {label}: boolean value {value!r} is not allowed.",
            error_code=error_code,
            exit_code=exit_code,
        )
    if isinstance(value, int):
        if value < 0:
            raise cli_util.CLIInputError(
                f"ERROR: Invalid {label}: expected non-negative integer, got {value}.",
                error_code=error_code,
                exit_code=exit_code,
            )
        return value
    if isinstance(value, str) and value.isdigit():
        return int(value)
    raise cli_util.CLIInputError(
        f"ERROR: Invalid {label}: expected non-negative integer, got {value!r}.",
        error_code=error_code,
        exit_code=exit_code,
    )


def _extract_cert_proof_tree_bindings(
    cert: dict[str, Any],
) -> tuple[str | None, str | None, str | None]:
    """Extract (proof_tree_path, proof_tree_sha256, bundle_manifest_sha256) from a cert."""
    tel = cert.get("telemetry")
    tel_dict = tel if isinstance(tel, dict) else {}

    path = cert.get("proof_tree_path")
    if path is not None and not isinstance(path, str):
        raise cli_util.CLIInputError(
            f"ERROR: Invalid 'proof_tree_path' in certificate: expected string, got {type(path).__name__}.",
            error_code="proof_tree_invalid_binding",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    def _pick_digest(field: str) -> str | None:
        top_val = cert.get(field)
        tel_val = tel_dict.get(field)
        for v in (top_val, tel_val):
            if v is not None and (not isinstance(v, str) or not v):
                raise cli_util.CLIInputError(
                    f"ERROR: Invalid '{field}' in certificate: expected non-empty string.",
                    error_code="proof_tree_invalid_binding",
                    exit_code=cli_util.EXIT_CONFIG_ERROR,
                )
        if top_val is not None and tel_val is not None and top_val != tel_val:
            raise cli_util.CLIInputError(
                f"ERROR: Conflicting '{field}' between certificate top-level and telemetry.",
                error_code="proof_tree_conflicting_binding",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        return top_val if top_val is not None else tel_val

    return (
        path,
        _pick_digest("proof_tree_sha256"),
        _pick_digest("bundle_manifest_sha256"),
    )


def reconcile_proof_tree_bindings(
    certs: list[dict[str, Any]],
    *,
    container: dict[str, Any] | None = None,
) -> tuple[str | None, str | None, str | None]:
    """Reconcile proof-tree path and digest bindings across a container and leaf certs."""
    sources: list[dict[str, Any]] = []
    if container is not None:
        sources.append(container)
    sources.extend(certs)

    paths: set[str] = set()
    pt_shas: set[str] = set()
    bm_shas: set[str] = set()
    for src in sources:
        if not isinstance(src, dict):
            continue
        p, pt_sha, bm_sha = _extract_cert_proof_tree_bindings(src)
        if p is not None:
            paths.add(p)
        if pt_sha is not None:
            pt_shas.add(pt_sha)
        if bm_sha is not None:
            bm_shas.add(bm_sha)

    if len(paths) > 1:
        raise cli_util.CLIInputError(
            "ERROR: Conflicting 'proof_tree_path' values across certificates.",
            error_code="proof_tree_conflicting_binding",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if len(pt_shas) > 1:
        raise cli_util.CLIInputError(
            "ERROR: Conflicting 'proof_tree_sha256' values across certificates.",
            error_code="proof_tree_conflicting_binding",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if len(bm_shas) > 1:
        raise cli_util.CLIInputError(
            "ERROR: Conflicting 'bundle_manifest_sha256' values across certificates.",
            error_code="proof_tree_conflicting_binding",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    return (
        next(iter(paths), None),
        next(iter(pt_shas), None),
        next(iter(bm_shas), None),
    )


def verify_proof_tree_file(
    proof_tree_path: str,
    validator_bin: str | None = None,
    timeout: float | None = 300,
    expected_sha256: str | None = None,
    min_bound: int | None = None,
) -> dict[str, Any]:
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
    if min_bound is not None:
        min_bound = _parse_non_negative_int(
            min_bound,
            "min_bound",
            error_code="proof_tree_invalid_min_bound",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if expected_sha256 is not None and (
        not isinstance(expected_sha256, str) or not expected_sha256
    ):
        raise cli_util.CLIInputError(
            "ERROR: expected_sha256 must be a non-empty hex string.",
            error_code="proof_tree_invalid_digest",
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

    try:
        with open(proof_tree_path, "rb") as handle:
            raw_bytes = handle.read()
    except OSError as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to read proof-tree certificate '{proof_tree_path}': {exc}",
            error_code="proof_tree_read_error",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        ) from exc

    computed_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    if expected_sha256 is not None and computed_sha256 != expected_sha256:
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree SHA-256 mismatch for '{proof_tree_path}'. "
            f"Expected: {expected_sha256}, Computed: {computed_sha256}",
            error_code="proof_tree_digest_mismatch",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )

    base_dir, validator_path = _resolve_validator_binary(validator_bin)
    env = _build_validator_env(base_dir)
    cmd = [validator_path, "--proof-tree", proof_tree_path]
    if expected_sha256 is not None:
        cmd.extend(["--expected-sha256", expected_sha256])
    if min_bound is not None:
        cmd.extend(["--min-bound", str(min_bound)])

    proc = _run_validator_cmd(
        cmd,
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

    verified_bound: int | None = None
    bound_match = _PROOF_TREE_BOUND_RE.search(proc.stdout or "")
    if bound_match:
        verified_bound = int(bound_match.group(1))
    else:
        try:
            parsed_tree = json.loads(raw_bytes.decode("utf-8"))
            if isinstance(parsed_tree, dict) and "bound" in parsed_tree:
                verified_bound = _parse_non_negative_int(
                    parsed_tree["bound"],
                    "proof-tree bound",
                    error_code="proof_tree_invalid_bound",
                    exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
                )
        except (UnicodeDecodeError, json.JSONDecodeError):
            verified_bound = None

    sha_match = _PROOF_TREE_SHA_RE.search(proc.stdout or "")
    verified_sha256 = sha_match.group(1).lower() if sha_match else computed_sha256

    if min_bound is not None:
        if verified_bound is None:
            raise cli_util.CLIInputError(
                f"ERROR: Unable to determine verified bound for '{proof_tree_path}' to satisfy min_bound={min_bound}.",
                error_code="proof_tree_bound_mismatch",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )
        if verified_bound < min_bound:
            raise cli_util.CLIInputError(
                f"ERROR: Proof-tree bound ({verified_bound}) is below required minimum bound ({min_bound}).",
                error_code="proof_tree_bound_mismatch",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )

    return {
        "proof_tree_path": proof_tree_path,
        "bound": str(verified_bound) if verified_bound is not None else None,
        "sha256": verified_sha256,
    }


def verify_proof_tree_bundle(
    bundle_path: str,
    validator_bin: str | None = None,
    workers: int | None = None,
    checkpoint_path: str | None = None,
    timeout: float | None = None,
    expected_manifest_sha256: str | None = None,
    min_bound: int | None = None,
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
    if min_bound is not None:
        min_bound = _parse_non_negative_int(
            min_bound,
            "min_bound",
            error_code="proof_tree_invalid_min_bound",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if expected_manifest_sha256 is not None and (
        not isinstance(expected_manifest_sha256, str) or not expected_manifest_sha256
    ):
        raise cli_util.CLIInputError(
            "ERROR: expected_manifest_sha256 must be a non-empty hex string.",
            error_code="proof_tree_invalid_digest",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    effective_workers = workers if workers is not None else max(1, os.cpu_count() or 1)

    try:
        with open(manifest_path, "rb") as handle:
            manifest_bytes = handle.read()
        manifest_sha256 = hashlib.sha256(manifest_bytes).hexdigest()
        manifest = json.loads(manifest_bytes.decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
        raise cli_util.CLIInputError(
            f"ERROR: Failed to read bundle manifest '{manifest_path}': {exc}",
            error_code="proof_tree_bundle_invalid_manifest",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        ) from exc

    if (
        expected_manifest_sha256 is not None
        and manifest_sha256 != expected_manifest_sha256
    ):
        raise cli_util.CLIInputError(
            f"ERROR: Bundle manifest SHA-256 mismatch for '{manifest_path}'. "
            f"Expected: {expected_manifest_sha256}, Computed: {manifest_sha256}",
            error_code="proof_tree_bundle_digest_mismatch",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )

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

    manifest_bound_int = _parse_non_negative_int(
        manifest["bound"],
        f"bundle manifest bound in '{manifest_path}'",
        error_code="proof_tree_bundle_invalid_manifest",
        exit_code=cli_util.EXIT_CONFIG_ERROR,
    )
    if min_bound is not None and manifest_bound_int < min_bound:
        raise cli_util.CLIInputError(
            f"ERROR: Bundle manifest bound ({manifest_bound_int}) is below required minimum bound ({min_bound}).",
            error_code="proof_tree_bound_mismatch",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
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
    max_level = 0
    sub_skeleton_shards = 0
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
        slevel = spec.get("level", 0)
        if (
            not isinstance(sid, str)
            or not sid
            or not isinstance(sfile, str)
            or not _is_safe_relative_bundle_path(sfile)
            or not isinstance(ssha, str)
            or isinstance(slevel, bool)
            or not isinstance(slevel, int)
            or slevel < 0
        ):
            raise cli_util.CLIInputError(
                f"ERROR: Malformed shard entry in bundle manifest '{manifest_path}'.",
                error_code="proof_tree_bundle_invalid_manifest",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        if slevel > max_level:
            max_level = slevel
        if slevel > 0:
            sub_skeleton_shards += 1
        if sid in seen_ids:
            raise cli_util.CLIInputError(
                f"ERROR: Duplicate shard_id '{sid}' in bundle manifest '{manifest_path}'.",
                error_code="proof_tree_bundle_invalid_manifest",
                exit_code=cli_util.EXIT_CONFIG_ERROR,
            )
        seen_ids.add(sid)

    base_dir, validator_path = _resolve_validator_binary(validator_bin)
    env = _build_validator_env(base_dir)

    # Step 1: Always verify root skeleton + root SHA-256 via Lean 4 with pinned manifest digest.
    skel_cmd = [
        validator_path,
        "--proof-tree-skeleton",
        manifest_path,
        "--expected-manifest-sha256",
        manifest_sha256,
    ]
    if min_bound is not None:
        skel_cmd.extend(["--min-bound", str(min_bound)])
    skel_proc = _run_validator_cmd(
        skel_cmd,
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

    newly_verified_count = 0
    if pending_specs:
        pool_workers = min(effective_workers, len(pending_specs))
        work_queue: queue.Queue[dict[str, Any]] = queue.Queue()
        for spec in pending_specs:
            work_queue.put(spec)
        stop_event = threading.Event()
        state_lock = threading.Lock()
        subproc_mod = resolve_verify_cert_attr("subprocess", subprocess)
        journal: _CheckpointJournal | None = (
            _CheckpointJournal(
                checkpoint_path=checkpoint_path,
                manifest_sha256=manifest_sha256,
                root_sha256=root_sha256,
                bound=str(manifest["bound"]),
                total_shards=len(shards),
            )
            if checkpoint_path
            else None
        )

        def _worker_loop() -> None:
            nonlocal newly_verified_count
            batch_cmd = [
                validator_path,
                "--proof-tree-shards-batch",
                manifest_path,
                "--expected-manifest-sha256",
                manifest_sha256,
            ]
            if min_bound is not None:
                batch_cmd.extend(["--min-bound", str(min_bound)])
            try:
                proc = subproc_mod.Popen(
                    batch_cmd,
                    env=env,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    bufsize=0,
                )
            except OSError as exc:
                stop_event.set()
                raise cli_util.CLIInputError(
                    f"ERROR: Failed to execute Lean 4 validator '{validator_path}': {exc}",
                    error_code="proof_tree_exec_error",
                    exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
                ) from exc

            try:
                assert proc.stdin is not None
                assert proc.stdout is not None
                assert proc.stderr is not None
                while not stop_event.is_set():
                    try:
                        spec = work_queue.get_nowait()
                    except queue.Empty:
                        break
                    sid = spec["shard_id"]
                    expected_sha = spec["sha256"]
                    try:
                        proc.stdin.write(f"{sid}\n".encode())
                        proc.stdin.flush()
                    except OSError as exc:
                        stop_event.set()
                        stderr_text = proc.stderr.read().decode(
                            "utf-8", errors="replace"
                        )
                        if stderr_text:
                            print(stderr_text.rstrip(), file=sys.stderr)
                        raise cli_util.CLIInputError(
                            f"ERROR: Lean 4 batch validator terminated while dispatching shard '{sid}' in '{manifest_path}': {exc}",
                            error_code="proof_tree_shard_rejected",
                            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
                        ) from exc

                    raw_line = _read_line_bytes_with_timeout(proc.stdout, timeout)
                    if raw_line is None:
                        stop_event.set()
                        proc.kill()
                        raise cli_util.CLIInputError(
                            f"ERROR: Lean 4 proof-tree checker timed out after {timeout}s while verifying shard '{sid}' in '{manifest_path}'.",
                            error_code="proof_tree_timeout",
                            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
                        )
                    if not raw_line:
                        stop_event.set()
                        stderr_text = proc.stderr.read().decode(
                            "utf-8", errors="replace"
                        )
                        if stderr_text:
                            print(stderr_text.rstrip(), file=sys.stderr)
                        rc = proc.wait()
                        raise cli_util.CLIInputError(
                            f"ERROR: Lean 4 shard checker exited unexpectedly while verifying shard '{sid}' in '{manifest_path}' (exit code {rc}).",
                            error_code="proof_tree_shard_rejected",
                            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
                        )

                    try:
                        resp = json.loads(raw_line.decode("utf-8"))
                    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
                        stop_event.set()
                        raise cli_util.CLIInputError(
                            f"ERROR: Malformed response from Lean 4 batch validator for shard '{sid}': {exc}",
                            error_code="proof_tree_shard_rejected",
                            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
                        ) from exc

                    if not isinstance(resp, dict) or not resp.get("ok"):
                        raw_err = resp.get("error") if isinstance(resp, dict) else None
                        err_msg = (
                            raw_err
                            if isinstance(raw_err, str)
                            else f"Shard '{sid}' rejected."
                        )
                        print(err_msg.rstrip(), file=sys.stderr)
                        stop_event.set()
                        raise cli_util.CLIInputError(
                            f"ERROR: Lean 4 shard checker rejected shard '{sid}' in '{manifest_path}'.",
                            error_code="proof_tree_shard_rejected",
                            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
                        )

                    msg = resp.get("message")
                    with state_lock:
                        if isinstance(msg, str) and msg:
                            print(msg.rstrip())
                        verified_shards[sid] = expected_sha
                        newly_verified_count += 1
                        if journal is not None:
                            journal.record_shard(sid, expected_sha)
            finally:
                try:
                    if proc.stdin is not None:
                        proc.stdin.close()
                except OSError:
                    pass
                try:
                    if stop_event.is_set():
                        proc.terminate()
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
                for pipe in (proc.stdout, proc.stderr):
                    if pipe is not None:
                        with contextlib.suppress(OSError):
                            pipe.close()

        try:
            with ThreadPoolExecutor(max_workers=pool_workers) as executor:
                futures = [executor.submit(_worker_loop) for _ in range(pool_workers)]
                first_exc: BaseException | None = None
                for future in as_completed(futures):
                    worker_exc = future.exception()
                    if worker_exc is not None and first_exc is None:
                        first_exc = worker_exc
                        stop_event.set()
                if first_exc is not None:
                    raise first_exc
        except BaseException:
            if journal is not None:
                journal.close()
            raise

        if journal is not None:
            journal.compact_and_remove(
                {
                    "manifest_sha256": manifest_sha256,
                    "root_sha256": root_sha256,
                    "bound": str(manifest["bound"]),
                    "total_shards": len(shards),
                    "verified_shards": verified_shards,
                }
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
        with contextlib.suppress(FileNotFoundError):
            os.unlink(_checkpoint_journal_path(checkpoint_path))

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
        "sub_skeleton_shards": sub_skeleton_shards,
        "max_level": max_level,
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
    embedded_proof_tree_sha256: str | None = None,
    embedded_bundle_manifest_sha256: str | None = None,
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
    if embedded_proof_tree_sha256 and embedded_bundle_manifest_sha256:
        raise cli_util.CLIInputError(
            "ERROR: Certificate cannot embed both 'proof_tree_sha256' and 'bundle_manifest_sha256'.",
            error_code="proof_tree_conflicting_binding",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if embedded_proof_tree_path and embedded_bundle_manifest_sha256:
        raise cli_util.CLIInputError(
            "ERROR: Certificate cannot embed both 'proof_tree_path' and 'bundle_manifest_sha256'.",
            error_code="proof_tree_conflicting_binding",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if cli_bundle and embedded_proof_tree_path:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree-bundle cannot be combined with a certificate that embeds 'proof_tree_path'.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if cli_proof_tree and embedded_proof_tree_path:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree cannot override a certificate that embeds 'proof_tree_path'.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if cli_bundle and embedded_proof_tree_sha256:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree-bundle cannot be combined with a certificate that embeds signed 'proof_tree_sha256'.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if cli_proof_tree and embedded_bundle_manifest_sha256:
        raise cli_util.CLIInputError(
            "ERROR: --proof-tree cannot be combined with a certificate that embeds signed 'bundle_manifest_sha256'.",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if embedded_bundle_manifest_sha256 and not cli_bundle:
        raise cli_util.CLIInputError(
            "ERROR: Certificate embeds signed 'bundle_manifest_sha256'; supply --proof-tree-bundle to verify it.",
            error_code="proof_tree_missing_artifact",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    if (
        embedded_proof_tree_sha256
        and not embedded_proof_tree_path
        and not cli_proof_tree
    ):
        raise cli_util.CLIInputError(
            "ERROR: Certificate embeds signed 'proof_tree_sha256'; supply --proof-tree to verify it.",
            error_code="proof_tree_missing_artifact",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )

    proof_tree_path = embedded_proof_tree_path or cli_proof_tree
    if not cli_bundle and not proof_tree_path:
        return

    target_max_log10 = summary.get("target_max_log10")
    if (
        target_max_log10 is None
        or isinstance(target_max_log10, bool)
        or not isinstance(target_max_log10, int)
        or target_max_log10 < 0
    ):
        raise cli_util.CLIInputError(
            "ERROR: Combined proof-tree verification requires a valid non-negative integer 'target_max_log10' in certificate telemetry.",
            error_code="proof_tree_missing_target_bound",
            exit_code=cli_util.EXIT_CONFIG_ERROR,
        )
    required_bound = 10**target_max_log10

    if cli_bundle:
        verify_proof_tree_bundle_fn = resolve_verify_cert_attr(
            "verify_proof_tree_bundle", verify_proof_tree_bundle
        )
        summary["proof_tree_bundle_path"] = cli_bundle
        bundle_kwargs: dict[str, Any] = {
            "validator_bin": validator_bin,
            "workers": workers,
            "checkpoint_path": checkpoint,
            "timeout": timeout,
            "min_bound": required_bound,
        }
        if embedded_bundle_manifest_sha256 is not None:
            bundle_kwargs["expected_manifest_sha256"] = embedded_bundle_manifest_sha256
        bundle_summary = verify_proof_tree_bundle_fn(cli_bundle, **bundle_kwargs)
        if not isinstance(bundle_summary, dict) or "bound" not in bundle_summary:
            raise cli_util.CLIInputError(
                "ERROR: Sharded proof-tree bundle verifier did not return a verified 'bound'.",
                error_code="proof_tree_bound_mismatch",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )
        verified_bound = _parse_non_negative_int(
            bundle_summary["bound"],
            "verified bundle bound",
            error_code="proof_tree_bound_mismatch",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
        if verified_bound < required_bound:
            raise cli_util.CLIInputError(
                f"ERROR: Proof-tree bundle bound ({verified_bound}) is below certificate target bound "
                f"10^{target_max_log10} ({required_bound}).",
                error_code="proof_tree_bound_mismatch",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )
        if (
            embedded_bundle_manifest_sha256 is not None
            and bundle_summary.get("manifest_sha256") != embedded_bundle_manifest_sha256
        ):
            raise cli_util.CLIInputError(
                f"ERROR: Verified bundle manifest SHA-256 ({bundle_summary.get('manifest_sha256')}) "
                f"does not match signed 'bundle_manifest_sha256' ({embedded_bundle_manifest_sha256}).",
                error_code="proof_tree_bundle_digest_mismatch",
                exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
            )
        summary["bundle"] = bundle_summary
        return

    assert proof_tree_path is not None
    verify_proof_tree_fn = resolve_verify_cert_attr(
        "verify_proof_tree_file", verify_proof_tree_file
    )
    summary["proof_tree_path"] = proof_tree_path
    pt_kwargs: dict[str, Any] = {
        "validator_bin": validator_bin,
        "min_bound": required_bound,
    }
    if timeout is not None:
        pt_kwargs["timeout"] = timeout
    if embedded_proof_tree_sha256 is not None:
        pt_kwargs["expected_sha256"] = embedded_proof_tree_sha256
    pt_result = verify_proof_tree_fn(proof_tree_path, **pt_kwargs)
    if not isinstance(pt_result, dict) or pt_result.get("bound") is None:
        raise cli_util.CLIInputError(
            "ERROR: Proof-tree verifier did not return a verified 'bound'.",
            error_code="proof_tree_bound_mismatch",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
    verified_pt_bound = _parse_non_negative_int(
        pt_result["bound"],
        "verified proof-tree bound",
        error_code="proof_tree_bound_mismatch",
        exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
    )
    if verified_pt_bound < required_bound:
        raise cli_util.CLIInputError(
            f"ERROR: Proof-tree bound ({verified_pt_bound}) is below certificate target bound "
            f"10^{target_max_log10} ({required_bound}).",
            error_code="proof_tree_bound_mismatch",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
    if (
        embedded_proof_tree_sha256 is not None
        and pt_result.get("sha256") != embedded_proof_tree_sha256
    ):
        raise cli_util.CLIInputError(
            f"ERROR: Verified proof-tree SHA-256 ({pt_result.get('sha256')}) "
            f"does not match signed 'proof_tree_sha256' ({embedded_proof_tree_sha256}).",
            error_code="proof_tree_digest_mismatch",
            exit_code=cli_util.EXIT_RUNTIME_IO_ERROR,
        )
    summary["proof_tree"] = pt_result
