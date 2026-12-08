"""Certificate utilities facade, native verification_lib loader, and re-exports."""

import importlib
import os
import sys
from pathlib import Path
from typing import Any

import env_util
import hash_util  # noqa: F401
import time_utils  # noqa: F401
from cert_lib.envelope import verify_meta_certificate_envelope  # noqa: F401
from cert_lib.json_loader import (  # noqa: F401
    DEFAULT_MAX_CERT_SIZE_MB,
    BoundedJSONLoader,
    CertificateError,
    CertificateValidationError,
    clean_source_py,
    count_non_literal_braces_py,
    get_max_cert_size_bytes,
    validate_file_size,
)
from cert_lib.schema import (  # noqa: F401
    ALLOWED_AXIOMS,
    CONJECTURAL_THEOREMS,
    CORE_THEOREMS,
    VerifiedManifestContext,
    compute_theorem_checksum,
    format_duration,
    validate_sidecar_schema,
    verify_manifest_chain,
    verify_theorem_checksum,
)
from cert_lib.signing import (  # noqa: F401
    _ed25519_generate_and_sign,
    create_signed_test_cert,
)
from matrix_utils import (  # noqa: F401
    compute_target_penalty,
    exact_det,
    gram_schmidt_ortho,
    mat_mul,
    verify_lll_conditions,
)

Ed25519PrivateKey: Any
Encoding: Any
PublicFormat: Any
try:
    from cryptography.hazmat.primitives.asymmetric.ed25519 import (
        Ed25519PrivateKey as _Ed25519PrivateKey,
    )
    from cryptography.hazmat.primitives.serialization import (
        Encoding as _Encoding,
    )
    from cryptography.hazmat.primitives.serialization import (
        PublicFormat as _PublicFormat,
    )

    Ed25519PrivateKey = _Ed25519PrivateKey
    Encoding = _Encoding
    PublicFormat = _PublicFormat
    _HAS_CRYPTOGRAPHY = True
except ImportError:
    Ed25519PrivateKey = None
    Encoding = None
    PublicFormat = None
    _HAS_CRYPTOGRAPHY = False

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
    import verification_lib

    _verification_lib_module = verification_lib
    hash_tcb = verification_lib.hash_tcb
    list_tcb_files = getattr(
        verification_lib, "list_tcb_files", _missing_verification_lib
    )
    hash_extension_tcb = verification_lib.hash_extension_tcb
    check_path_continuity = verification_lib.check_path_continuity
    compute_verus_hashes = verification_lib.compute_verus_hashes
except ModuleNotFoundError as exc:
    _has_verification_lib = False
    _verification_lib_missing = exc.name == "verification_lib"
    _verification_lib_load_error = exc
    hash_tcb = _missing_verification_lib
    list_tcb_files = _missing_verification_lib
    hash_extension_tcb = _missing_verification_lib
    check_path_continuity = _missing_verification_lib
    compute_verus_hashes = _missing_verification_lib
except (ImportError, OSError) as exc:
    _has_verification_lib = False
    _verification_lib_missing = False
    _verification_lib_load_error = exc
    hash_tcb = _missing_verification_lib
    list_tcb_files = _missing_verification_lib
    hash_extension_tcb = _missing_verification_lib
    check_path_continuity = _missing_verification_lib
    compute_verus_hashes = _missing_verification_lib


def reload_verification_lib(search_dir: str | Path | None = None) -> bool:
    """
    Attempt to import (or re-import) the native verification_lib extension,
    optionally prepending search_dir to sys.path. Updates module-level bindings
    and diagnostic error state.
    """
    global \
        _has_verification_lib, \
        _verification_lib_missing, \
        _verification_lib_load_error
    global _verification_lib_module, hash_tcb, list_tcb_files, hash_extension_tcb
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
        list_tcb_files = getattr(mod, "list_tcb_files", _missing_verification_lib)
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
        list_tcb_files = _missing_verification_lib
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
        list_tcb_files = _missing_verification_lib
        hash_extension_tcb = _missing_verification_lib
        check_path_continuity = _missing_verification_lib
        compute_verus_hashes = _missing_verification_lib
        return False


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
        env_util.check_deprecated_env_vars()
        if expected_manifest_hash is not None:
            cert = native_lib.validate_certificate(
                cert_json_str, trusted_key.strip(), expected_manifest_hash
            )
        else:
            cert = native_lib.validate_certificate(cert_json_str, trusted_key.strip())
    except Exception as e:
        raise CertificateValidationError(f"Validation failed: {e}") from e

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
