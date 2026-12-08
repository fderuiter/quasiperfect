from collections.abc import Mapping
import dataclasses
import hashlib
import importlib
import json
import os
import subprocess
import sys
from pathlib import Path
from types import MappingProxyType
from typing import Any

try:
    from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # type: ignore
        Ed25519PrivateKey,
    )
    from cryptography.hazmat.primitives.serialization import (  # type: ignore
        Encoding,
        PublicFormat,
    )

    _HAS_CRYPTOGRAPHY = True
except ImportError:
    Ed25519PrivateKey = None  # type: ignore
    Encoding = None  # type: ignore
    PublicFormat = None  # type: ignore
    _HAS_CRYPTOGRAPHY = False

import env_util
import hash_util

from matrix_utils import (  # noqa: F401
    exact_det,
    mat_mul,
    gram_schmidt_ortho,
    verify_lll_conditions,
    compute_target_penalty,
)


def clean_source_py(content: str) -> str:
    cleaned = []
    chars = list(content)
    i = 0
    n = len(chars)

    state = "Normal"
    depth = 0

    while i < n:
        if state == "Normal":
            if i + 1 < n and chars[i] == "/" and chars[i + 1] == "/":
                state = "InLineComment"
                i += 2
            elif i + 1 < n and chars[i] == "/" and chars[i + 1] == "*":
                state = "InBlockComment"
                depth = 1
                i += 2
            elif chars[i] == '"':
                state = "InString"
                cleaned.append('"')
                i += 1
            elif chars[i] == "'":
                state = "InChar"
                cleaned.append("'")
                i += 1
            else:
                cleaned.append(chars[i])
                i += 1
        elif state == "InString":
            if chars[i] == "\\":
                cleaned.append("\\")
                if i + 1 < n:
                    cleaned.append(chars[i + 1])
                    i += 2
                else:
                    i += 1
            elif chars[i] == '"':
                state = "Normal"
                cleaned.append('"')
                i += 1
            else:
                cleaned.append(chars[i])
                i += 1
        elif state == "InChar":
            if chars[i] == "\\":
                cleaned.append("\\")
                if i + 1 < n:
                    cleaned.append(chars[i + 1])
                    i += 2
                else:
                    i += 1
            elif chars[i] == "'":
                state = "Normal"
                cleaned.append("'")
                i += 1
            else:
                cleaned.append(chars[i])
                i += 1
        elif state == "InLineComment":
            if chars[i] == "\n":
                state = "Normal"
                cleaned.append("\n")
                i += 1
            else:
                i += 1
        elif state == "InBlockComment":
            if i + 1 < n and chars[i] == "/" and chars[i + 1] == "*":
                depth += 1
                i += 2
            elif i + 1 < n and chars[i] == "*" and chars[i + 1] == "/":
                depth -= 1
                if depth == 0:
                    state = "Normal"
                i += 2
            elif chars[i] == "\n":
                cleaned.append("\n")
                i += 1
            else:
                i += 1
    return "".join(cleaned)


def count_non_literal_braces_py(line: str) -> tuple[int, int]:
    chars = list(line)
    open_count = 0
    close_count = 0
    in_string = False
    in_char = False
    i = 0
    n = len(chars)

    while i < n:
        if in_string:
            if chars[i] == "\\":
                i += 2
            elif chars[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
        elif in_char:
            if chars[i] == "\\":
                i += 2
            elif chars[i] == "'":
                in_char = False
                i += 1
            else:
                i += 1
        else:
            if chars[i] == '"':
                in_string = True
                i += 1
            elif chars[i] == "'":
                in_char = True
                i += 1
            elif chars[i] == "{":
                open_count += 1
                i += 1
            elif chars[i] == "}":
                close_count += 1
                i += 1
            else:
                i += 1
    return open_count, close_count


_VERIFICATION_LIB_RECOVERY_CMD = "make -C ualbf-project verification-lib"


def require_verification_lib() -> Any:
    """
    Ensure the native verification_lib extension is loaded and return the module.
    Distinguishes missing-module errors from ABI/symbol/load errors and reports
    one accurate recovery command.
    """
    if _has_verification_lib and _verification_lib_module is not None:
        return _verification_lib_module

    if _verification_lib_load_error is not None and not _verification_lib_missing:
        err_type = type(_verification_lib_load_error).__name__
        raise ImportError(
            f"Native verification_lib failed to load ({err_type}: {_verification_lib_load_error}). "
            f"Rebuild it with `{_VERIFICATION_LIB_RECOVERY_CMD}`."
        ) from _verification_lib_load_error

    cause = (
        f" ({_verification_lib_load_error})"
        if _verification_lib_load_error is not None
        else ""
    )
    raise ImportError(
        f"Native verification_lib not found{cause}. "
        f"Build it with `{_VERIFICATION_LIB_RECOVERY_CMD}`."
    ) from _verification_lib_load_error


def _missing_verification_lib(*args: Any, **kwargs: Any) -> Any:
    require_verification_lib()
    raise ImportError(
        f"Native verification_lib not found. Build it with `{_VERIFICATION_LIB_RECOVERY_CMD}`."
    )


_has_verification_lib: bool = True
_verification_lib_missing: bool = False
_verification_lib_load_error: BaseException | None = None
_verification_lib_module: Any = None
try:
    import verification_lib  # type: ignore

    _verification_lib_module = verification_lib
    hash_tcb = verification_lib.hash_tcb
    hash_extension_tcb = verification_lib.hash_extension_tcb
    check_path_continuity = verification_lib.check_path_continuity
    compute_verus_hashes = verification_lib.compute_verus_hashes
except ModuleNotFoundError as exc:
    _has_verification_lib = False
    _verification_lib_missing = exc.name == "verification_lib"
    _verification_lib_load_error = exc
    hash_tcb = _missing_verification_lib
    hash_extension_tcb = _missing_verification_lib
    check_path_continuity = _missing_verification_lib
    compute_verus_hashes = _missing_verification_lib
except (ImportError, OSError) as exc:
    _has_verification_lib = False
    _verification_lib_missing = False
    _verification_lib_load_error = exc
    hash_tcb = _missing_verification_lib
    hash_extension_tcb = _missing_verification_lib
    check_path_continuity = _missing_verification_lib
    compute_verus_hashes = _missing_verification_lib


def reload_verification_lib(search_dir: str | Path | None = None) -> bool:
    """
    Attempt to import (or re-import) the native verification_lib extension,
    optionally prepending search_dir to sys.path. Updates module-level bindings
    and diagnostic error state.
    """
    global _has_verification_lib, _verification_lib_missing, _verification_lib_load_error
    global _verification_lib_module, hash_tcb, hash_extension_tcb
    global check_path_continuity, compute_verus_hashes

    if search_dir is not None:
        search_str = str(search_dir)
        if search_str not in sys.path:
            sys.path.insert(0, search_str)

    importlib.invalidate_caches()
    sys.modules.pop("verification_lib", None)
    try:
        mod = importlib.import_module("verification_lib")
        _verification_lib_module = mod
        hash_tcb = mod.hash_tcb
        hash_extension_tcb = mod.hash_extension_tcb
        check_path_continuity = mod.check_path_continuity
        compute_verus_hashes = mod.compute_verus_hashes
        _has_verification_lib = True
        _verification_lib_missing = False
        _verification_lib_load_error = None
        return True
    except ModuleNotFoundError as exc:
        _verification_lib_module = None
        _has_verification_lib = False
        _verification_lib_missing = exc.name == "verification_lib"
        _verification_lib_load_error = exc
        hash_tcb = _missing_verification_lib
        hash_extension_tcb = _missing_verification_lib
        check_path_continuity = _missing_verification_lib
        compute_verus_hashes = _missing_verification_lib
        return False
    except (ImportError, OSError) as exc:
        _verification_lib_module = None
        _has_verification_lib = False
        _verification_lib_missing = False
        _verification_lib_load_error = exc
        hash_tcb = _missing_verification_lib
        hash_extension_tcb = _missing_verification_lib
        check_path_continuity = _missing_verification_lib
        compute_verus_hashes = _missing_verification_lib
        return False


CertificateError = hash_util.CertificateError

CertificateValidationError = hash_util.CertificateValidationError


class BoundedJSONLoader:
    """
    Encapsulates JSON deserialization and certificate file reading with
    streaming size limits and AST depth verification to prevent resource exhaustion.
    """

    DEFAULT_MAX_SIZE_BYTES = 10 * 1024 * 1024  # 10 MB
    DEFAULT_MAX_DEPTH = 10

    def __init__(
        self,
        max_size_bytes: int = DEFAULT_MAX_SIZE_BYTES,
        max_depth: int = DEFAULT_MAX_DEPTH,
    ):
        self.max_size_bytes = max_size_bytes
        self.max_depth = max_depth

    def _lexical_prescan_depth(self, payload: str | bytes | bytearray) -> None:
        """
        Performs an O(N) iterative single-pass lexical pre-scan over raw JSON text or bytes
        to calculate container nesting depth prior to invoking json.loads.
        Raises CertificateValidationError immediately if peak nesting depth exceeds self.max_depth.
        """
        current_depth = 0
        in_string = False
        is_escaped = False
        max_depth = self.max_depth

        if isinstance(payload, (bytes, bytearray)):
            for b in payload:
                if in_string:
                    if is_escaped:
                        is_escaped = False
                    elif b == 92:  # \
                        is_escaped = True
                    elif b == 34:  # "
                        in_string = False
                else:
                    if b == 34:  # "
                        in_string = True
                    elif b == 123 or b == 91:  # { or [
                        current_depth += 1
                        if current_depth > max_depth:
                            raise CertificateValidationError(
                                f"JSON container nesting depth ({current_depth}) exceeds maximum allowed limit of {max_depth} levels."
                            )
                    elif b == 125 or b == 93:  # } or ]
                        if current_depth > 0:
                            current_depth -= 1
        elif isinstance(payload, str):
            for ch in payload:
                if in_string:
                    if is_escaped:
                        is_escaped = False
                    elif ch == "\\":
                        is_escaped = True
                    elif ch == '"':
                        in_string = False
                else:
                    if ch == '"':
                        in_string = True
                    elif ch == "{" or ch == "[":
                        current_depth += 1
                        if current_depth > max_depth:
                            raise CertificateValidationError(
                                f"JSON container nesting depth ({current_depth}) exceeds maximum allowed limit of {max_depth} levels."
                            )
                    elif ch == "}" or ch == "]":
                        if current_depth > 0:
                            current_depth -= 1
        else:
            raise CertificateValidationError(
                f"Invalid JSON input type: {type(payload)}"
            )

    def _verify_depth(self, obj: Any, current_depth: int = 0) -> None:
        if current_depth > self.max_depth:
            raise CertificateValidationError(
                f"JSON object nesting depth ({current_depth}) exceeds maximum allowed limit of {self.max_depth} levels."
            )
        if isinstance(obj, dict):
            for v in obj.values():
                self._verify_depth(v, current_depth + 1)
        elif isinstance(obj, list):
            for item in obj:
                self._verify_depth(item, current_depth + 1)

    def read_file_bytes(self, filepath_or_file: Any, chunk_size: int = 65536) -> bytes:
        if isinstance(filepath_or_file, (str, bytes, os.PathLike)):
            if not os.path.exists(filepath_or_file):
                path_str = (
                    filepath_or_file.decode("utf-8", errors="replace")
                    if isinstance(filepath_or_file, bytes)
                    else os.fspath(filepath_or_file)
                )
                raise CertificateValidationError(f"File not found: {path_str}")
            with open(filepath_or_file, "rb") as f:
                return self._read_stream_bytes(f, chunk_size=chunk_size)
        elif hasattr(filepath_or_file, "read"):
            return self._read_stream_bytes(filepath_or_file, chunk_size=chunk_size)
        else:
            raise CertificateValidationError(
                f"Invalid file source: {type(filepath_or_file)}"
            )

    def _read_stream_bytes(self, fp: Any, chunk_size: int = 65536) -> bytes:
        chunks = []
        total_size = 0
        while True:
            chunk = fp.read(chunk_size)
            if not chunk:
                break
            if isinstance(chunk, str):
                chunk = chunk.encode("utf-8")
            total_size += len(chunk)
            if total_size > self.max_size_bytes:
                raise CertificateValidationError(
                    f"File payload size ({total_size} bytes) exceeds maximum allowed limit of {self.max_size_bytes} bytes."
                )
            chunks.append(chunk)
        return b"".join(chunks)

    def read_file_text(
        self, filepath_or_file: Any, encoding: str = "utf-8", chunk_size: int = 65536
    ) -> str:
        data_bytes = self.read_file_bytes(filepath_or_file, chunk_size=chunk_size)
        try:
            return data_bytes.decode(encoding)
        except UnicodeDecodeError as e:
            raise CertificateValidationError(
                f"Invalid encoding ({encoding}) in file: {e}"
            )

    def loads(self, s: str | bytes | bytearray, **kwargs: Any) -> Any:
        encoding = kwargs.pop("encoding", "utf-8")
        if isinstance(s, (bytes, bytearray)):
            byte_len = len(s)
            text = s.decode(encoding)
        elif isinstance(s, str):
            byte_len = len(s.encode("utf-8"))
            text = s
        else:
            raise CertificateValidationError(f"Invalid JSON input type: {type(s)}")

        if byte_len > self.max_size_bytes:
            raise CertificateValidationError(
                f"JSON payload size ({byte_len} bytes) exceeds maximum allowed limit of {self.max_size_bytes} bytes."
            )

        self._lexical_prescan_depth(s)

        try:
            data = json.loads(text, **kwargs)
        except json.JSONDecodeError as e:
            raise CertificateValidationError(f"Invalid JSON payload: {e}")
        except CertificateValidationError:
            raise
        except Exception as e:
            raise CertificateValidationError(f"Failed to parse JSON payload: {e}")

        self._verify_depth(data, current_depth=0)
        return data

    def load(self, fp: Any, encoding: str = "utf-8", **kwargs: Any) -> Any:
        text = self.read_file_text(fp, encoding=encoding)
        return self.loads(text, **kwargs)

    def load_file(self, filepath: Any, encoding: str = "utf-8", **kwargs: Any) -> Any:
        return self.load(filepath, encoding=encoding, **kwargs)


def validate_sidecar_schema(sidecar_path: str) -> None:
    """
    Streams and validates line-by-line schema and numerical integrity for an overflow sidecar log.

    Each non-empty line must parse as a JSON object matching SearchEvent::Overflow schema:
    {"event": "overflow", "p": "<decimal string>", "pow": <non-negative integer>}

    Raises:
        CertificateValidationError: If any line is malformed, missing required fields,
                                    contains unexpected fields, or has incorrect types.
    """
    if not os.path.exists(sidecar_path):
        raise CertificateValidationError(f"Sidecar log file not found: {sidecar_path}")

    try:
        with open(sidecar_path, "r", encoding="utf-8") as f:
            for line_num, line in enumerate(f, start=1):
                line_str = line.strip()
                if not line_str:
                    continue
                try:
                    record = json.loads(line_str)
                except json.JSONDecodeError as e:
                    raise CertificateValidationError(
                        f"Line {line_num}: invalid JSON syntax in record '{line_str}': {e}"
                    )
                if not isinstance(record, dict):
                    raise CertificateValidationError(
                        f"Line {line_num}: record is not a JSON object: '{line_str}'"
                    )

                event_type = record.get("event")
                actual_keys = set(record.keys())

                if event_type == "overflow":
                    expected_keys = {"event", "p", "pow"}
                    if actual_keys != expected_keys:
                        missing = expected_keys - actual_keys
                        extra = actual_keys - expected_keys
                        err_msg = (
                            f"Line {line_num}: schema mismatch in record '{line_str}'."
                        )
                        if missing:
                            err_msg += f" Missing required key(s): {sorted(missing)}."
                        if extra:
                            err_msg += f" Unexpected extra key(s): {sorted(extra)}."
                        raise CertificateValidationError(err_msg)

                    if not isinstance(record["p"], str) or not record["p"].isdigit():
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'p' field value in record '{line_str}' (expected decimal string)"
                        )

                    if (
                        not isinstance(record["pow"], int)
                        or isinstance(record["pow"], bool)
                        or record["pow"] < 0
                    ):
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'pow' field value in record '{line_str}' (expected non-negative integer)"
                        )
                elif event_type == "unresolved_candidate":
                    expected_keys = {"event", "n_l", "z", "required_s_r", "reason"}
                    if actual_keys != expected_keys:
                        missing = expected_keys - actual_keys
                        extra = actual_keys - expected_keys
                        err_msg = (
                            f"Line {line_num}: schema mismatch in record '{line_str}'."
                        )
                        if missing:
                            err_msg += f" Missing required key(s): {sorted(missing)}."
                        if extra:
                            err_msg += f" Unexpected extra key(s): {sorted(extra)}."
                        raise CertificateValidationError(err_msg)

                    for num_field in ("n_l", "z", "required_s_r"):
                        val = record[num_field]
                        if not isinstance(val, str) or not val.isdigit():
                            raise CertificateValidationError(
                                f"Line {line_num}: invalid '{num_field}' field value in record '{line_str}' (expected decimal string)"
                            )
                    if not isinstance(record["reason"], str) or not record["reason"]:
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'reason' field value in record '{line_str}' (expected non-empty string)"
                        )
                else:
                    if "event" not in record:
                        raise CertificateValidationError(
                            f"Line {line_num}: schema mismatch in record '{line_str}'. Missing required key(s): ['event']."
                        )
                    raise CertificateValidationError(
                        f"Line {line_num}: invalid 'event' value in record '{line_str}' (expected 'overflow' or 'unresolved_candidate', got '{event_type}')"
                    )
    except UnicodeDecodeError as e:
        raise CertificateValidationError(
            f"Sidecar log contains invalid UTF-8 encoding: {e}"
        )


DEFAULT_MAX_CERT_SIZE_MB = 10.0


def get_max_cert_size_bytes() -> int:
    """Returns the maximum allowed certificate file size in bytes based on UALBF_MAX_CERT_SIZE_MB."""
    try:
        val = env_util.get_env_var("UALBF_MAX_CERT_SIZE_MB", DEFAULT_MAX_CERT_SIZE_MB)
        if isinstance(val, (int, float)) and val > 0:
            return int(val * 1024 * 1024)
    except (ValueError, TypeError):
        pass
    return int(DEFAULT_MAX_CERT_SIZE_MB * 1024 * 1024)


def validate_file_size(file_path: str, max_bytes: int | None = None) -> None:
    """Validates that the given file size does not exceed max_bytes prior to reading."""
    if max_bytes is None:
        max_bytes = get_max_cert_size_bytes()

    if os.path.exists(file_path):
        file_size = os.path.getsize(file_path)
        if file_size > max_bytes:
            actual_mb = file_size / (1024 * 1024)
            max_mb = max_bytes / (1024 * 1024)
            raise CertificateValidationError(
                f"File size of '{file_path}' ({actual_mb:.2f} MB / {file_size} bytes) "
                f"exceeds maximum allowed limit of {max_mb:.2f} MB ({max_bytes} bytes)."
            )


@dataclasses.dataclass(frozen=True)
class VerifiedManifestContext:
    """
    Immutable, run-scoped snapshot of verified certificate-independent manifest,
    bounds, TCB, Lean proof file, and theorem checks.

    Never cache or share across separate verification invocations.
    """

    manifest_path: str
    manifest_hash: str
    manifest: dict[str, Any]
    bounds_manifest_hash: str
    bounds_path: str = ""
    repo_root: str | None = None
    computed_logic_hash: str | None = None
    computed_ext_hash: str | None = None
    file_hashes: Mapping[str, str] = dataclasses.field(
        default_factory=lambda: MappingProxyType({})
    )
    allow_missing_sources: bool = False
    has_physical_files: bool = True
    total_theorems: int = 0
    unconditional_proven_count: int = 0
    conjectural_count: int = 0
    proof_files_count: int = 0
    _ext_hash_checked: bool = dataclasses.field(
        default=False, repr=False, compare=False
    )
    _ext_hash_error: Exception | None = dataclasses.field(
        default=None, repr=False, compare=False
    )

    def __post_init__(self) -> None:
        if not isinstance(self.file_hashes, MappingProxyType):
            object.__setattr__(
                self, "file_hashes", MappingProxyType(dict(self.file_hashes))
            )

    def get_or_compute_extension_hash(self) -> tuple[str | None, Exception | None]:
        """Lazily computes and caches the GPU extension TCB hash once per run."""
        if not self._ext_hash_checked:
            if self.repo_root is not None:
                try:
                    ext_hash = hash_extension_tcb(self.repo_root)
                    object.__setattr__(self, "computed_ext_hash", ext_hash)
                except Exception as ext_e:
                    object.__setattr__(self, "_ext_hash_error", ext_e)
            object.__setattr__(self, "_ext_hash_checked", True)
        return self.computed_ext_hash, self._ext_hash_error


def validate_cert_json(
    cert_json_str: str,
    trusted_public_key: str | None = None,
    expected_manifest_hash: str | None = None,
) -> dict:
    """
    Validates an in-memory exhaustion certificate JSON string.
    Enforces byte size limits and deprecated environment variable checks before
    delegating to the shared Rust native library.
    """
    if not isinstance(cert_json_str, str):
        raise CertificateValidationError(
            f"Certificate JSON payload must be a string, got {type(cert_json_str).__name__}."
        )

    max_bytes = get_max_cert_size_bytes()
    byte_len = len(cert_json_str.encode("utf-8"))
    if byte_len > max_bytes:
        actual_mb = byte_len / (1024 * 1024)
        max_mb = max_bytes / (1024 * 1024)
        raise CertificateValidationError(
            f"Certificate payload size ({actual_mb:.2f} MB / {byte_len} bytes) "
            f"exceeds maximum allowed limit of {max_mb:.2f} MB ({max_bytes} bytes)."
        )

    native_lib = require_verification_lib()

    trusted_key = trusted_public_key or env_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY")
    if not trusted_key or not trusted_key.strip():
        print(
            "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set).",
            file=sys.stderr,
        )
        raise CertificateValidationError(
            "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set)."
        )

    try:
        # Halt execution on deprecated flags
        env_util.check_deprecated_env_vars()

        # The native library validates the signature, key, and structure
        if expected_manifest_hash is not None:
            cert = native_lib.validate_certificate(
                cert_json_str, trusted_key.strip(), expected_manifest_hash
            )
        else:
            cert = native_lib.validate_certificate(cert_json_str, trusted_key.strip())
    except Exception as e:
        raise CertificateValidationError(f"Validation failed: {e}")

    return cert


def load_and_validate_cert(
    cert_path, trusted_public_key=None, expected_manifest_hash=None
):
    """
    Loads and validates an exhaustion certificate from the given path.
    Delegates to the shared Rust native library to ensure 100% schema parity
    and correct cryptographic logic.
    """
    if not os.path.exists(cert_path):
        raise CertificateValidationError(f"Certificate file not found: {cert_path}")

    validate_file_size(cert_path)

    loader = BoundedJSONLoader()
    cert_str = loader.read_file_text(cert_path)

    return validate_cert_json(
        cert_str,
        trusted_public_key=trusted_public_key,
        expected_manifest_hash=expected_manifest_hash,
    )


CORE_THEOREMS = [
    "UALBF.Engine.ruleA_safe",
    "UALBF.Engine.ruleB_safe",
    "UALBF.Engine.prasad_sunitha_component_bound",
    "UALBF.Engine.prasad_sunitha_component_bound_qpn",
    "UALBF.Engine.coprime_3_component_bound_qpn",
    "UALBF.Engine.baseline_component_bound_qpn",
    "UALBF.Engine.prasad_sunitha_component_bound_div_5_coprime_3",
    "UALBF.Engine.prasad_sunitha_component_bound_hagis1982",
    "UALBF.Engine.CyclotomicGraph.forced_inclusion",
    "UALBF.Engine.CyclotomicGraph.transitive_forced_inclusion",
    "UALBF.Engine.CyclotomicGraph.transitive_reachability_soundness",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness",
    "UALBF.Engine.Bipartition.prefix_sigma_coprime",
    "UALBF.Engine.Bipartition.ambs_suffix_target",
    "UALBF.Engine.Bipartition.no_solution_no_qpn",
    "UALBF.QPN.AbundancyBound.qpn_abundancy_target",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound",
    "UALBF.QPN.AbundancyBound.abundancy_starvation",
    "UALBF.QPN.Obstruction.legendre_cattaneo_obstruction",
    "UALBF.QPN.BasicProperties.qpn_is_odd_square",
    "UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound",
    "UALBF.QPN.PrasadSunitha.qpn_coprime_3_omega_bound",
    "UALBF.QPN.PrasadSunitha.qpn_div_5_coprime_3_omega_bound",
    "UALBF.QPN.PrasadSunitha.qpn_omega_bound",
    "UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_3",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_9",
    "UALBF.QPN.TouchardQPN.qpn_sigma_mod_24",
    "UALBF.Engine.TouchardBridge.touchard_bridge",
    "UALBF.Engine.TouchardBridge.reachability_soundness",
    "UALBF.FFI.fromU512_toU512",
    "UALBF.FFI.toU512_fromU512",
    "UALBF.FFI.fromU512_eq_fromU512Fast",
    "UALBF.FFI.modInverse_spec",
    "UALBF.FFI.ualbf_mod_inverse_opt_eq",
    "UALBF.FFI.ualbf_mod_inverse_ok_limbs_eq",
    "UALBF.FFI.ualbf_mod_inverse_limb_eq",
    "UALBF.FFI.ualbf_check_crt_1155_limbs_eq",
    "UALBF.FFI.U512.w0_mk",
    "UALBF.FFI.U512.w1_mk",
    "UALBF.FFI.U512.w2_mk",
    "UALBF.FFI.U512.w3_mk",
    "UALBF.FFI.U512.w4_mk",
    "UALBF.FFI.U512.w5_mk",
    "UALBF.FFI.U512.w6_mk",
    "UALBF.FFI.U512.w7_mk",
    "UALBF.Engine.Mod1155Bridge.mod_eq_of_mod_eq_of_dvd",
    "UALBF.Engine.Mod1155Bridge.mod1155_to_mod3",
    "UALBF.Engine.Mod1155Bridge.mod1155_to_mod5",
    "UALBF.Engine.Mod1155Bridge.mod1155_to_mod7",
    "UALBF.Engine.Mod1155Bridge.mod1155_to_mod11",
    "UALBF.Engine.Mod1155Bridge.mod1155_soundness",
    "UALBF.Engine.Mod1155Bridge.ualbf_check_crt_1155_sound",
    "UALBF.Fixed64.scaleBoundCeil_conservative",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_3",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_5",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_9",
    "UALBF.Engine.Mod3Bridge.ualbf_check_mod_3_soundness_ffi",
    "UALBF.Engine.Mod3Bridge.qpn_coprime_3_sigma_mod_3",
    "UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness",
    "UALBF.Engine.Mod5Bridge.ualbf_check_mod_5_soundness_ffi",
    "UALBF.Engine.SieveSoundness.ModularSieve",
    "UALBF.QPN.AbundancyBound.lean_abundancy_starvation_theorem",
    "UALBF.QPN.AbundancyBound.verify_starvation_pruning",
    "UALBF.QPN.AbundancyBound.is_starved_bound",
    "UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
    "UALBF.Engine.CyclotomicGraph.is_cdg_forced_pruned",
    "UALBF.Engine.Bipartition.coprime_multiplicative_nonlinear",
    "UALBF.Engine.Bipartition.coprime_multiplicative",
    "UALBF.Engine.Bipartition.disjoint_by_construction",
    "UALBF.QPN.PrasadSunitha.verify_prasad_sunitha",
    "UALBF.QPN.TouchardQPN.screen_mod_8",
    "UALBF.QPN.Obstruction.is_valid_mod_8",
    "UALBF.Engine.SieveSoundness.passes_raycast_sieve_spec",
    "UALBF.Engine.SieveSoundness.verified_passes_raycast_sieve",
    "UALBF.Engine.CyclotomicGraph.zsigmondy_preconditions_satisfied",
    "UALBF.Engine.CyclotomicGraph.proof_verify_zsigmondy_preconditions",
    "UALBF.Pure.Arithmetic.lemma_composite_has_prime_factor_le_sqrt",
    "UALBF.Pure.Arithmetic.lemma_smallest_factor_is_prime",
    "UALBF.Pure.Arithmetic.lemma_modpow_mod_divisibility",
    "UALBF.Pure.Arithmetic.lemma_modpow_add_mul",
    "UALBF.Pure.Arithmetic.lemma_order_exists",
    "UALBF.Pure.Arithmetic.lemma_order_prime_factor",
    "UALBF.Pure.Arithmetic.lemma_divisibility_bounds",
    "UALBF.Pure.Arithmetic.lemma_fermat_little_theorem",
    "UALBF.Pure.Arithmetic.lemma_order_le_p_minus_1",
    "UALBF.Pure.Arithmetic.lemma_square_comparison_contradiction",
    "UALBF.Pure.Arithmetic.lemma_f_squared_gt_n_minus_1",
    "UALBF.Pure.Arithmetic.lemma_pocklington_certificate",
    "UALBF.Pure.Arithmetic.lemma_divisibility_transitive",
    "UALBF.Certificate.Soundness.checkCert_sound",
]

CONJECTURAL_THEOREMS = [
    "UALBF.Pure.ABCConjecture.derive_conjectural_ceiling",
    "UALBF.Pure.ABCConjecture.conjectural_ceiling_size_exclusion",
]

# No Lean axioms are whitelisted: any `axiom` reached by a core theorem fails the audit.
ALLOWED_AXIOMS: set[str] = set()


import time_utils


def format_duration(seconds: float, style: str = "short") -> str:
    """Unified duration formatting helper."""
    if seconds < 0:
        return "—"

    d, h, m, s = time_utils.decompose_duration(seconds)
    total_hours = d * 24 + h

    if style == "short":
        if total_hours > 0:
            return f"{total_hours + m/60.0:.1f}h"
        elif m > 0:
            return f"{m + s/60.0:.1f}m"
        else:
            return f"{s}s"
    elif style == "full":
        return f"{total_hours} hours, {m} minutes, {s} seconds"
    return str(seconds)


def verify_manifest_chain(
    manifest: dict,
    manifest_path: str,
    bounds_path: str,
    precomputed_manifest_hash: str | None = None,
    manifest_data: dict | None = None,
    verify_bounds: bool = True,
) -> None:
    """
    Validates proof manifest hashes and bounds manifest hashes in a single call.

    Raises CertificateValidationError if any part of the chain of trust fails validation.
    """
    if precomputed_manifest_hash is None or manifest_data is None:
        if not os.path.exists(manifest_path):
            raise CertificateValidationError(
                f"Proof manifest '{manifest_path}' not found, cannot verify chain of trust."
            )

    computed_manifest_hash = (
        precomputed_manifest_hash
        if precomputed_manifest_hash is not None
        else hash_util.hash_file_bounded(manifest_path)
    )
    expected_manifest_hash = manifest.get("manifest_hash")
    if expected_manifest_hash and computed_manifest_hash != expected_manifest_hash:
        raise CertificateValidationError(
            f"Manifest hash mismatch!\nExpected: {expected_manifest_hash}\nGot:      {computed_manifest_hash}"
        )

    resolved_manifest_data = (
        manifest_data
        if manifest_data is not None
        else BoundedJSONLoader().load_file(manifest_path)
    )
    expected_bounds_hash = resolved_manifest_data.get("bounds_manifest_hash")
    if not expected_bounds_hash:
        raise CertificateValidationError(
            "Proof manifest does not contain bounds_manifest_hash"
        )

    if verify_bounds:
        if not os.path.exists(bounds_path):
            raise CertificateValidationError(
                f"Bounds manifest '{bounds_path}' not found but hash is specified in proof manifest."
            )

        computed_bounds_hash = hash_util.hash_file_bounded(bounds_path)
        if computed_bounds_hash != expected_bounds_hash:
            raise CertificateValidationError(
                f"Bounds manifest hash mismatch!\nExpected: {expected_bounds_hash}\nGot:      {computed_bounds_hash}"
            )


def get_verus_proof_hashes(rust_src_dir: str | Path) -> dict[str, str]:
    """
    Scans Rust source files (verus_proofs.rs, lean_export.rs) in rust_src_dir
    and returns computed function digest maps.
    """
    require_verification_lib()
    verus_hashes: dict[str, str] = {}
    rust_src_path = Path(rust_src_dir)
    loader = BoundedJSONLoader()
    for verus_file in ["verus_proofs.rs", "lean_export.rs"]:
        file_path = rust_src_path / verus_file
        if file_path.is_file():
            rf_text = loader.read_file_text(file_path)
            verus_hashes.update(compute_verus_hashes(rf_text))
    return dict(sorted(verus_hashes.items()))


def compute_theorem_checksum(
    thm: dict,
    manifest_path: str | None = None,
    allow_missing_sources: bool = False,
    file_hash_cache: Mapping[str, str] | None = None,
) -> str | None:
    """
    Compute the checksum for a single theorem entry.
    Uses the physical file content hash bounded by size limits when the file exists.
    If file_hash_cache contains thm["file"], returns the cached digest without reading disk.
    If the physical proof file is missing, returns None unless metadata fallback
    is explicitly enabled via allow_missing_sources or UALBF_ALLOW_MISSING_SOURCES=1.
    """
    if file_hash_cache is not None and thm["file"] in file_hash_cache:
        return file_hash_cache[thm["file"]]

    base_dir = os.path.dirname(os.path.abspath(__file__))
    file_path = os.path.join(base_dir, "lean4-proofs", thm["file"])

    if not os.path.exists(file_path) and manifest_path:
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        file_path = os.path.join(manifest_dir, "lean4-proofs", thm["file"])
        if not os.path.exists(file_path):
            file_path = os.path.join(manifest_dir, thm["file"])

    if not os.path.exists(file_path):
        file_path = os.path.join("lean4-proofs", thm["file"])

    if os.path.exists(file_path):
        return hash_util.hash_file_bounded(file_path)

    explicit_fallback = allow_missing_sources or env_util.get_env_var(
        "UALBF_ALLOW_MISSING_SOURCES", False
    )
    if explicit_fallback:
        return hash_util.hash_theorem_metadata(thm["name"], thm["file"], thm["status"])
    return None


def verify_theorem_checksum(
    thm: dict,
    manifest_path: str | None = None,
    allow_missing_sources: bool = False,
    file_hash_cache: Mapping[str, str] | None = None,
) -> bool:
    """
    Compute and verify the checksum for a single theorem entry.
    The checksum is computed using the physical file content hash bounded by size limits.
    If the physical proof file is missing, returns False unless metadata fallback
    is explicitly enabled via allow_missing_sources parameter or UALBF_ALLOW_MISSING_SOURCES=1.
    """
    computed = compute_theorem_checksum(
        thm,
        manifest_path=manifest_path,
        allow_missing_sources=allow_missing_sources,
        file_hash_cache=file_hash_cache,
    )
    if computed is None:
        return False
    return computed == thm.get("checksum", "")


def _ed25519_generate_and_sign(
    payload_bytes: bytes, secret_key: bytes | None = None
) -> tuple[str, str]:
    """Pure Python RFC 8032 Ed25519 key generation and signing fallback."""
    if secret_key is None:
        secret_key = os.urandom(32)
    elif len(secret_key) != 32:
        raise ValueError("Secret key must be 32 bytes")

    q = 2**252 + 27742317777372353535851937790883648493
    r = 2**255 - 19
    d = -121665 * pow(121666, r - 2, r) % r
    I = pow(2, (r - 1) // 4, r)

    def inv(x: int) -> int:
        return pow(x, r - 2, r)

    def xrecover(y: int) -> int:
        xx = (y * y - 1) * inv(d * y * y + 1)
        x = pow(xx, (r + 3) // 8, r)
        if (x * x - xx) % r != 0:
            x = (x * I) % r
        if x % 2 != 0:
            x = r - x
        return x

    By = 4 * inv(5) % r
    Bx = xrecover(By)
    B = (Bx, By)

    def edwards(P: tuple[int, int], Q: tuple[int, int]) -> tuple[int, int]:
        x1, y1 = P
        x2, y2 = Q
        x3 = (x1 * y2 + x2 * y1) * inv(1 + d * x1 * x2 * y1 * y2) % r
        y3 = (y1 * y2 + x1 * x2) * inv(1 - d * x1 * x2 * y1 * y2) % r
        return (x3, y3)

    def scalarmult(P: tuple[int, int], e: int) -> tuple[int, int]:
        if e == 0:
            return (0, 1)
        Q = scalarmult(P, e // 2)
        Q = edwards(Q, Q)
        if e & 1:
            Q = edwards(Q, P)
        return Q

    def encodepoint(P: tuple[int, int]) -> bytes:
        x, y = P
        bits = (y & ((1 << 255) - 1)) | ((x & 1) << 255)
        return bits.to_bytes(32, "little")

    def H(m: bytes) -> bytes:
        return hashlib.sha512(m).digest()

    h = H(secret_key[:32])
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254

    A = scalarmult(B, a)
    A_bytes = encodepoint(A)

    r_int = int.from_bytes(H(h[32:] + payload_bytes), "little") % q
    R = scalarmult(B, r_int)
    R_bytes = encodepoint(R)

    k = int.from_bytes(H(R_bytes + A_bytes + payload_bytes), "little") % q
    S = (r_int + k * a) % q
    sig_bytes = R_bytes + S.to_bytes(32, "little")

    return A_bytes.hex(), sig_bytes.hex()


def create_signed_test_cert(
    manifest_path: str,
    bounds_path: str | None = None,
    extra_telemetry: dict | None = None,
    commit_hash: str | None = None,
) -> tuple[dict, str]:
    """
    Creates an Ed25519-signed test certificate for testing and CI paper sync verification.
    Returns (cert_dict, public_key_hex).
    """
    mbytes = BoundedJSONLoader().read_file_bytes(manifest_path)
    manifest_hash = hash_util.hash_bytes(mbytes)

    project_root = os.path.dirname(os.path.abspath(__file__))
    verified_logic_hash = hash_tcb(project_root)

    if commit_hash is None:
        try:
            commit_hash = subprocess.check_output(
                ["git", "rev-parse", "HEAD"],
                cwd=project_root,
                text=True,
                stderr=subprocess.DEVNULL,
            ).strip()
        except Exception:
            commit_hash = "unknown"

    if bounds_path is None:
        default_bounds = os.path.join(project_root, "bounds_manifest.json")
        if os.path.exists(default_bounds):
            bounds_path = default_bounds

    target_min = 37
    target_max = 43
    if bounds_path and os.path.exists(bounds_path):
        try:
            bdata = BoundedJSONLoader().load_file(bounds_path)
            sb = bdata.get("search_bounds", {})
            if "target_min_log10" in sb and isinstance(sb["target_min_log10"], dict):
                target_min = sb["target_min_log10"].get("value", target_min)
            if "target_max_log10" in sb and isinstance(sb["target_max_log10"], dict):
                target_max = sb["target_max_log10"].get("value", target_max)
        except Exception:
            pass

    tel = {
        "phase1_execution_time_ms": 100,
        "phase2_execution_time_ms": 5000,
        "total_branches_searched": 1000,
        "abundance_pruned": 200,
        "raycast_pruned": 0,
        "target_min_log10": target_min,
        "target_max_log10": target_max,
    }
    if extra_telemetry:
        tel.update(extra_telemetry)

    map_obj = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "total_branches_searched": tel["total_branches_searched"],
        "target_min_log10": tel["target_min_log10"],
        "target_max_log10": tel["target_max_log10"],
        "trace_hash": tel.get("trace_hash", ""),
        "factorization_depth": tel.get("factorization_depth", 0),
    }
    if "path_ranges" in tel:
        map_obj["path_ranges"] = tel["path_ranges"]
    if "math_interruptions" in tel:
        map_obj["math_interruptions"] = tel["math_interruptions"]
    if "bounds_exceeded" in tel:
        map_obj["bounds_exceeded"] = tel["bounds_exceeded"]

    payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
    if _HAS_CRYPTOGRAPHY and Ed25519PrivateKey is not None:
        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()  # type: ignore[arg-type]
        sig_hex = priv.sign(payload.encode("utf-8")).hex()
    else:
        pub_hex, sig_hex = _ed25519_generate_and_sign(payload.encode("utf-8"))

    cert_data = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": sig_hex,
        "engine_version": "1.0.0",
        "commit_hash": commit_hash,
        "telemetry": tel,
    }

    return cert_data, pub_hex


def verify_meta_certificate_envelope(
    meta_cert_data: dict,
    manifest_path: str,
    verified_leaf_certs: list[dict],
    precomputed_manifest_hash: str | None = None,
) -> dict:
    """
    Validates top-level meta-certificate envelope integrity, manifest hash binding,
    aggregated signatures matching verified leaf certificates, and re-aggregated telemetry.

    Parameters:
        meta_cert_data (dict): Parsed meta-certificate payload dictionary.
        manifest_path (str): Path to the proof manifest file.
        verified_leaf_certs (list[dict]): List of verified leaf certificate dictionaries in exact order.

    Returns:
        dict: The verified meta_cert_data dictionary.

    Raises:
        CertificateValidationError: On any schema, manifest hash, node count, signature array,
                                    or re-aggregated telemetry mismatch.
    """
    env_util.check_deprecated_env_vars()

    if not isinstance(meta_cert_data, dict):
        raise CertificateValidationError("Meta-certificate data must be a dictionary.")

    # 1. Top-level schema validation
    required_keys = {
        "meta_manifest_hash": str,
        "aggregated_signatures": list,
        "telemetry": dict,
        "total_nodes": int,
    }

    for key, expected_type in required_keys.items():
        if key not in meta_cert_data:
            raise CertificateValidationError(
                f"Meta-certificate missing required top-level key '{key}'."
            )
        val = meta_cert_data[key]
        if expected_type is int and isinstance(val, bool):
            raise CertificateValidationError(
                f"Meta-certificate top-level key '{key}' must be an integer, got bool."
            )
        if not isinstance(val, expected_type):
            raise CertificateValidationError(
                f"Meta-certificate top-level key '{key}' must be of type {expected_type.__name__}, got {type(val).__name__}."
            )

    # 2. Top-level manifest hash validation
    if precomputed_manifest_hash is not None:
        computed_manifest_hash = precomputed_manifest_hash
    else:
        if not os.path.exists(manifest_path):
            raise CertificateValidationError(
                f"Proof manifest file not found: '{manifest_path}'"
            )

        computed_manifest_hash = hash_util.hash_file_bounded(manifest_path)
    if meta_cert_data["meta_manifest_hash"] != computed_manifest_hash:
        raise CertificateValidationError(
            f"Top-level meta_manifest_hash mismatch!\nExpected: {computed_manifest_hash}\nGot:      {meta_cert_data['meta_manifest_hash']}"
        )

    # 3. Total nodes validation
    if not isinstance(verified_leaf_certs, list):
        raise CertificateValidationError(
            "verified_leaf_certs parameter must be a list."
        )

    if len(verified_leaf_certs) == 0:
        raise CertificateValidationError(
            "Cannot verify meta-certificate envelope with empty leaf certificate array."
        )

    if meta_cert_data["total_nodes"] != len(verified_leaf_certs):
        raise CertificateValidationError(
            f"Meta-certificate total_nodes ({meta_cert_data['total_nodes']}) does not match "
            f"verified leaf certificate count ({len(verified_leaf_certs)})."
        )

    # 4. Aggregated signatures validation
    aggregated_sigs = meta_cert_data["aggregated_signatures"]
    if len(aggregated_sigs) != len(verified_leaf_certs):
        raise CertificateValidationError(
            f"Meta-certificate aggregated_signatures length ({len(aggregated_sigs)}) "
            f"does not match verified leaf certificate count ({len(verified_leaf_certs)})."
        )

    for idx, (sig, leaf) in enumerate(zip(aggregated_sigs, verified_leaf_certs)):
        if not isinstance(sig, str):
            raise CertificateValidationError(
                f"Aggregated signature at index {idx} must be a string."
            )
        if not isinstance(leaf, dict):
            raise CertificateValidationError(
                f"Leaf certificate at index {idx} must be a dictionary."
            )
        leaf_sig = leaf.get("signature")
        if not leaf_sig or sig != leaf_sig:
            raise CertificateValidationError(
                f"Aggregated signature at index {idx} does not match leaf certificate signature.\n"
                f"Expected: {leaf_sig}\n"
                f"Got:      {sig}"
            )

    # 5. Leaf telemetry re-aggregation validation
    for idx, leaf in enumerate(verified_leaf_certs):
        if "telemetry" not in leaf or not isinstance(leaf["telemetry"], dict):
            raise CertificateValidationError(
                f"Leaf certificate at index {idx} is missing a valid 'telemetry' dictionary."
            )

    leaf_tels = [leaf["telemetry"] for leaf in verified_leaf_certs]

    sum_fields = [
        "total_branches_searched",
        "abundance_pruned",
        "raycast_pruned",
        "phase2_execution_time_ms",
        "total_execution_time_ms",
        "math_interruptions",
    ]

    for f in sum_fields:
        for idx, t in enumerate(leaf_tels):
            if f not in t:
                raise CertificateValidationError(
                    f"Leaf certificate telemetry at index {idx} is missing required field '{f}'."
                )

    if "target_min_log10" not in leaf_tels[0]:
        raise CertificateValidationError(
            "Leaf certificate telemetry at index 0 is missing 'target_min_log10'."
        )
    if "target_max_log10" not in leaf_tels[-1]:
        raise CertificateValidationError(
            "Leaf certificate telemetry at last index is missing 'target_max_log10'."
        )

    expected_telemetry = {
        "target_min_log10": leaf_tels[0]["target_min_log10"],
        "target_max_log10": leaf_tels[-1]["target_max_log10"],
    }
    for f in sum_fields:
        expected_telemetry[f] = sum(t[f] for t in leaf_tels)

    if expected_telemetry.get("math_interruptions", 0) > 0:
        raise CertificateValidationError(
            f"Meta-certificate envelope contains non-zero math_interruptions ({expected_telemetry['math_interruptions']})."
        )

    top_telemetry = meta_cert_data["telemetry"]
    for field, expected_val in expected_telemetry.items():
        if field not in top_telemetry:
            raise CertificateValidationError(
                f"Top-level telemetry missing required field '{field}'."
            )
        actual_val = top_telemetry[field]
        if actual_val != expected_val:
            raise CertificateValidationError(
                f"Top-level telemetry field '{field}' mismatch!\n"
                f"Expected re-aggregated value: {expected_val}\n"
                f"Got:                          {actual_val}"
            )

    return meta_cert_data
