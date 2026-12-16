"""Pure-Python certificate and manifest utilities for paper ingestion and verification."""

from __future__ import annotations

import hashlib
import json
import os
import sys
from pathlib import Path
from typing import Any

import env_util
import hash_util
import time_utils
from hash_util import CertificateError, CertificateValidationError

__all__ = [
    "ALLOWED_AXIOMS",
    "DEFAULT_MAX_CERT_SIZE_MB",
    "BoundedJSONLoader",
    "CertificateError",
    "CertificateValidationError",
    "Ed25519PrivateKey",
    "Ed25519PublicKey",
    "Encoding",
    "PublicFormat",
    "_HAS_CRYPTOGRAPHY",
    "_ed25519_generate_and_sign",
    "create_signed_test_cert",
    "format_duration",
    "get_max_cert_size_bytes",
    "hash_util",
    "load_and_validate_cert",
    "time_utils",
    "validate_cert_json",
    "validate_file_size",
    "verify_manifest_chain",
]

DEFAULT_MAX_CERT_SIZE_MB: float = 10.0
ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

Ed25519PrivateKey: Any
Ed25519PublicKey: Any
Encoding: Any
PublicFormat: Any
try:
    from cryptography.exceptions import InvalidSignature as _InvalidSignature
    from cryptography.hazmat.primitives.asymmetric.ed25519 import (
        Ed25519PrivateKey as _Ed25519PrivateKey,
    )
    from cryptography.hazmat.primitives.asymmetric.ed25519 import (
        Ed25519PublicKey as _Ed25519PublicKey,
    )
    from cryptography.hazmat.primitives.serialization import (
        Encoding as _Encoding,
    )
    from cryptography.hazmat.primitives.serialization import (
        PublicFormat as _PublicFormat,
    )

    Ed25519PrivateKey = _Ed25519PrivateKey
    Ed25519PublicKey = _Ed25519PublicKey
    Encoding = _Encoding
    PublicFormat = _PublicFormat
    _InvalidSignatureErr: type[BaseException] = _InvalidSignature
    _HAS_CRYPTOGRAPHY = True
except ImportError:
    Ed25519PrivateKey = None
    Ed25519PublicKey = None
    Encoding = None
    PublicFormat = None
    _InvalidSignatureErr = ValueError
    _HAS_CRYPTOGRAPHY = False


def get_max_cert_size_bytes() -> int:
    """Return the maximum permitted JSON/certificate payload size in bytes."""
    raw = env_util.get_env_var("UALBF_MAX_CERT_SIZE_MB", DEFAULT_MAX_CERT_SIZE_MB)
    try:
        mb = float(raw)
        if mb > 0:
            return int(mb * 1024 * 1024)
    except (TypeError, ValueError):
        pass
    return int(DEFAULT_MAX_CERT_SIZE_MB * 1024 * 1024)


def validate_file_size(filepath: str | Path, max_bytes: int | None = None) -> int:
    """Validate that a file exists and does not exceed max_bytes."""
    path = Path(filepath)
    if not path.is_file():
        raise CertificateValidationError(f"File not found: {filepath}")
    limit = max_bytes if max_bytes is not None else get_max_cert_size_bytes()
    size = path.stat().st_size
    if size > limit:
        actual_mb = size / (1024 * 1024)
        max_mb = limit / (1024 * 1024)
        raise CertificateValidationError(
            f"File size of '{filepath}' ({actual_mb:.2f} MB / {size} bytes) "
            f"exceeds maximum allowed limit of {max_mb:.2f} MB ({limit} bytes)."
        )
    return size


class BoundedJSONLoader:
    """Memory-bounded JSON file loader enforcing file size limits."""

    def __init__(self, max_bytes: int | None = None) -> None:
        self.max_bytes = max_bytes

    def _effective_limit(self) -> int:
        return (
            self.max_bytes if self.max_bytes is not None else get_max_cert_size_bytes()
        )

    def read_file_bytes(self, filepath: str | Path) -> bytes:
        limit = self._effective_limit()
        validate_file_size(filepath, max_bytes=limit)
        data = Path(filepath).read_bytes()
        if len(data) > limit:
            raise CertificateValidationError(
                f"File '{filepath}' exceeds maximum allowed limit of {limit} bytes."
            )
        return data

    def read_file_text(self, filepath: str | Path, encoding: str = "utf-8") -> str:
        return self.read_file_bytes(filepath).decode(encoding)

    def load_file(self, filepath: str | Path) -> Any:
        text = self.read_file_text(filepath)
        try:
            return json.loads(text)
        except json.JSONDecodeError as exc:
            raise CertificateValidationError(
                f"Invalid JSON in '{filepath}': {exc}"
            ) from exc


def format_duration(seconds: int | float, style: str = "short") -> str:
    """Format a duration in seconds for human-readable or LaTeX reporting."""
    if seconds < 0:
        return "—"
    if style == "short":
        if seconds < 60:
            return f"{int(seconds)}s"
        if seconds < 3600:
            mins = seconds / 60.0
            return f"{int(mins)}m" if mins.is_integer() else f"{mins:.1f}m"
        hours = seconds / 3600.0
        return f"{int(hours)}h" if hours.is_integer() else f"{hours:.1f}h"
    if style == "full":
        d, h, m, s = time_utils.decompose_duration(seconds)
        parts: list[str] = []
        if d > 0:
            parts.append(f"{d}d")
        if h > 0:
            parts.append(f"{h}h")
        if m > 0:
            parts.append(f"{m}m")
        if s > 0 or not parts:
            parts.append(f"{s}s")
        return " ".join(parts)
    raise ValueError(f"Unsupported duration style: {style!r}")


def verify_manifest_chain(
    cert: dict[str, Any],
    proof_manifest_path: str | Path,
    bounds_manifest_path: str | Path | None = None,
) -> None:
    """Verify hash linkage between certificate and manifest.json (or legacy split manifests)."""
    loader = BoundedJSONLoader()
    proof_bytes = loader.read_file_bytes(proof_manifest_path)

    proof_data = json.loads(proof_bytes.decode("utf-8"))
    if not isinstance(proof_data, dict):
        raise CertificateValidationError("manifest.json must be a JSON object.")

    is_unified = bounds_manifest_path is None or (
        Path(proof_manifest_path).resolve() == Path(bounds_manifest_path).resolve()
    )

    if is_unified:
        if not isinstance(proof_data.get("bounds"), dict):
            raise CertificateValidationError(
                "Unified manifest.json is missing required 'bounds' object."
            )
    else:
        assert bounds_manifest_path is not None
        bounds_bytes = loader.read_file_bytes(bounds_manifest_path)
        actual_bounds_hash = hashlib.sha256(bounds_bytes).hexdigest()
        expected_bounds_hash = proof_data.get("bounds_manifest_hash")
        if expected_bounds_hash and expected_bounds_hash != actual_bounds_hash:
            raise CertificateValidationError(
                "bounds_manifest_hash mismatch between proof_manifest.json and bounds_manifest.json."
            )

    cert_manifest_hash = cert.get("manifest_hash")
    if cert_manifest_hash:
        actual_proof_hash = hashlib.sha256(proof_bytes).hexdigest()
        if cert_manifest_hash != actual_proof_hash:
            raise CertificateValidationError(
                "manifest_hash mismatch between certificate and manifest."
            )


def _canonical_cert_payload(cert: dict[str, Any]) -> bytes:
    telemetry = cert.get("telemetry")
    if not isinstance(telemetry, dict):
        raise CertificateValidationError(
            "Certificate missing required 'telemetry' object."
        )
    payload_obj: dict[str, Any] = {
        "manifest_hash": cert.get("manifest_hash", ""),
        "verified_logic_hash": cert.get("verified_logic_hash", ""),
        "total_branches_searched": telemetry.get("total_branches_searched", 0),
        "target_min_log10": telemetry.get("target_min_log10", 0),
        "target_max_log10": telemetry.get("target_max_log10", 0),
        "trace_hash": telemetry.get("trace_hash", cert.get("trace_hash", "")),
        "factorization_depth": telemetry.get(
            "factorization_depth", cert.get("factorization_depth", 0)
        ),
    }
    if "path_ranges" in telemetry:
        payload_obj["path_ranges"] = telemetry["path_ranges"]
    if "is_synthetic" in cert:
        payload_obj["is_synthetic"] = cert["is_synthetic"]
    return json.dumps(payload_obj, separators=(",", ":"), sort_keys=True).encode(
        "utf-8"
    )


def _ed25519_generate_and_sign(
    payload: bytes, secret_key: bytes | None = None
) -> tuple[str, str]:
    """Sign payload with an Ed25519 key (generated or 32-byte raw seed)."""
    if not _HAS_CRYPTOGRAPHY or Ed25519PrivateKey is None:
        raise CertificateValidationError(
            "cryptography package is required for Ed25519 signing."
        )
    if secret_key is not None:
        if len(secret_key) != 32:
            raise ValueError("Ed25519 secret_key must be exactly 32 bytes.")
        priv = Ed25519PrivateKey.from_private_bytes(secret_key)
    else:
        priv = Ed25519PrivateKey.generate()
    sig = priv.sign(payload)
    pub = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    return pub.hex(), sig.hex()


def create_signed_test_cert(
    manifest_path: str | Path,
    *,
    total_branches: int = 42,
    target_min_log10: int = 35,
    target_max_log10: int = 37,
    verified_logic_hash: str | None = None,
    secret_key: bytes | None = None,
) -> tuple[dict[str, Any], str]:
    """Create a cryptographically signed synthetic certificate for tests."""
    manifest_bytes = Path(manifest_path).read_bytes()
    manifest_hash = hashlib.sha256(manifest_bytes).hexdigest()
    logic_hash = verified_logic_hash or ("aabbccdd" * 8)
    cert: dict[str, Any] = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": logic_hash,
        "is_synthetic": True,
        "telemetry": {
            "target_min_log10": target_min_log10,
            "target_max_log10": target_max_log10,
            "sieve_limit": 250000,
            "max_exponent": 4,
            "prefix_stop": 100000000000,
            "total_branches_searched": total_branches,
            "abundance_pruned": 0,
            "search_space_density": 0.0,
            "phase2_execution_time_ms": 0,
            "path_ranges": [{"start_bound": [], "end_bound": []}],
        },
    }
    payload = _canonical_cert_payload(cert)
    pub_hex, sig_hex = _ed25519_generate_and_sign(payload, secret_key=secret_key)
    cert["signature"] = sig_hex
    cert["public_key"] = pub_hex
    return cert, pub_hex


def validate_cert_json(
    cert_json_str: str,
    trusted_public_key: str | None = None,
    expected_manifest_hash: str | None = None,
) -> dict[str, Any]:
    """Validate an in-memory certificate JSON string using pure-Python Ed25519 checks."""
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

    trusted_key = trusted_public_key or env_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY")
    if not trusted_key or not str(trusted_key).strip():
        print(
            "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set).",
            file=sys.stderr,
        )
        raise CertificateValidationError(
            "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set)."
        )
    trusted_key_hex = str(trusted_key).strip().lower()

    env_util.check_deprecated_env_vars()

    try:
        cert = json.loads(cert_json_str)
    except json.JSONDecodeError as exc:
        raise CertificateValidationError(f"Invalid certificate JSON: {exc}") from exc

    if not isinstance(cert, dict):
        raise CertificateValidationError("Certificate JSON must be an object.")

    if expected_manifest_hash is not None and (
        cert.get("manifest_hash") != expected_manifest_hash
    ):
        raise CertificateValidationError(
            "Certificate manifest_hash does not match expected_manifest_hash."
        )

    sig_hex = cert.get("signature")
    if not isinstance(sig_hex, str) or not sig_hex:
        raise CertificateValidationError("Certificate missing required 'signature'.")

    pub_hex = cert.get("public_key")
    if isinstance(pub_hex, str) and pub_hex.lower() != trusted_key_hex:
        raise CertificateValidationError(
            "Certificate public_key does not match trusted public key."
        )

    if not _HAS_CRYPTOGRAPHY or Ed25519PublicKey is None:
        raise CertificateValidationError(
            "cryptography package is required for Ed25519 signature verification."
        )

    try:
        pub_key = Ed25519PublicKey.from_public_bytes(bytes.fromhex(trusted_key_hex))
        sig_bytes = bytes.fromhex(sig_hex)
        payload = _canonical_cert_payload(cert)
        pub_key.verify(sig_bytes, payload)
    except (_InvalidSignatureErr, ValueError) as exc:
        raise CertificateValidationError(
            f"Invalid cryptographic signature: {exc}"
        ) from exc

    return cert


def load_and_validate_cert(
    cert_path: str,
    trusted_public_key: str | None = None,
    expected_manifest_hash: str | None = None,
) -> dict[str, Any]:
    """Load and validate a certificate file from disk."""
    if not os.path.exists(cert_path):
        raise CertificateValidationError(f"Certificate file not found: {cert_path}")

    validate_file_size(cert_path)
    cert_str = BoundedJSONLoader().read_file_text(cert_path)
    return validate_cert_json(
        cert_str,
        trusted_public_key=trusted_public_key,
        expected_manifest_hash=expected_manifest_hash,
    )
