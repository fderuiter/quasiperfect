"""Unit tests for pure-Python cert_util.py."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

import cert_util
from cert_util import (
    BoundedJSONLoader,
    CertificateValidationError,
    format_duration,
    get_max_cert_size_bytes,
    load_and_validate_cert,
    validate_file_size,
    verify_manifest_chain,
)


def test_format_duration_short_and_full() -> None:
    assert format_duration(-1) == "—"
    assert format_duration(45) == "45s"
    assert format_duration(120) == "2m"
    assert format_duration(90) == "1.5m"
    assert format_duration(3600) == "1h"
    assert format_duration(5400) == "1.5h"
    assert format_duration(90061, style="full") == "1d 1h 1m 1s"
    assert format_duration(0, style="full") == "0s"
    with pytest.raises(ValueError, match="Unsupported duration style"):
        format_duration(10, style="invalid")


def test_validate_file_size_and_bounded_loader(tmp_path: Path) -> None:
    sample = tmp_path / "sample.json"
    sample.write_text(json.dumps({"ok": True}), encoding="utf-8")

    assert validate_file_size(sample, max_bytes=1024) == sample.stat().st_size
    assert BoundedJSONLoader(max_bytes=1024).load_file(sample) == {"ok": True}

    with pytest.raises(CertificateValidationError, match="exceeds maximum"):
        validate_file_size(sample, max_bytes=2)

    with pytest.raises(CertificateValidationError, match="File not found"):
        validate_file_size(tmp_path / "missing.json")

    bad = tmp_path / "bad.json"
    bad.write_text("{not valid json", encoding="utf-8")
    with pytest.raises(CertificateValidationError, match="Invalid JSON"):
        BoundedJSONLoader(max_bytes=1024).load_file(bad)


def test_get_max_cert_size_bytes_env_override(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("UALBF_MAX_CERT_SIZE_MB", "2.5")
    assert get_max_cert_size_bytes() == int(2.5 * 1024 * 1024)
    monkeypatch.setenv("UALBF_MAX_CERT_SIZE_MB", "invalid")
    with pytest.raises(ValueError, match="UALBF_MAX_CERT_SIZE_MB"):
        get_max_cert_size_bytes()


def test_verify_manifest_chain_success_and_mismatch(tmp_path: Path) -> None:
    bounds_path = tmp_path / "bounds_manifest.json"
    bounds_bytes = b'{"euler_ceiling":{"num":20067,"den":10000}}\n'
    bounds_path.write_bytes(bounds_bytes)
    bounds_hash = hashlib.sha256(bounds_bytes).hexdigest()

    proof_path = tmp_path / "proof_manifest.json"
    proof_bytes = json.dumps(
        {"status": "verified", "bounds_manifest_hash": bounds_hash}
    ).encode("utf-8")
    proof_path.write_bytes(proof_bytes)
    proof_hash = hashlib.sha256(proof_bytes).hexdigest()

    verify_manifest_chain({"manifest_hash": proof_hash}, proof_path, bounds_path)

    with pytest.raises(CertificateValidationError, match="manifest_hash mismatch"):
        verify_manifest_chain({"manifest_hash": "0" * 64}, proof_path, bounds_path)

    bad_proof = tmp_path / "bad_proof.json"
    bad_proof.write_text(
        json.dumps({"status": "verified", "bounds_manifest_hash": "f" * 64}),
        encoding="utf-8",
    )
    with pytest.raises(
        CertificateValidationError, match="bounds_manifest_hash mismatch"
    ):
        verify_manifest_chain({}, bad_proof, bounds_path)


def test_create_and_validate_signed_test_cert(tmp_path: Path) -> None:
    if not cert_util._HAS_CRYPTOGRAPHY:
        pytest.skip("cryptography not installed")

    manifest_path = tmp_path / "proof_manifest.json"
    manifest_path.write_text('{"status":"verified","theorems":[]}\n', encoding="utf-8")
    manifest_hash = hashlib.sha256(manifest_path.read_bytes()).hexdigest()

    cert, pub_hex = cert_util.create_signed_test_cert(manifest_path=manifest_path)
    assert cert["is_synthetic"] is True

    cert_path = tmp_path / "cert.json"
    cert_path.write_text(json.dumps(cert), encoding="utf-8")

    loaded = load_and_validate_cert(
        str(cert_path),
        trusted_public_key=pub_hex,
        expected_manifest_hash=manifest_hash,
    )
    assert loaded["manifest_hash"] == manifest_hash

    tampered = dict(cert)
    del tampered["is_synthetic"]
    tampered_path = tmp_path / "tampered.json"
    tampered_path.write_text(json.dumps(tampered), encoding="utf-8")
    with pytest.raises(
        CertificateValidationError, match="Invalid cryptographic signature"
    ):
        load_and_validate_cert(
            str(tampered_path),
            trusted_public_key=pub_hex,
            expected_manifest_hash=manifest_hash,
        )
