"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib
import json
import os
import subprocess  # noqa: F401
import sys  # noqa: F401
import tempfile  # noqa: F401
from unittest import mock

import pytest

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # noqa: F401
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # noqa: F401
    Encoding,
    PublicFormat,
)
from verify_cert_helpers import (  # noqa: F401
    _CURRENT_EXPECTED_LOGIC_HASH,
    build_cert,
    make_manifest,
    mock_hash_tcb,
    sign_payload,
    write_files,
    write_mock_manifest_files,
)

import cert_util  # noqa: F401
from cert_util import (
    CertificateValidationError,
    load_and_validate_cert,
)
from verify_cert import (  # noqa: F401
    check_continuity,
    verify_certificate,
    verify_telemetry_paths,
    verify_trace_file,
)


class TestMissingFiles:
    def test_missing_cert_exits_1(self, tmp_path):
        cert_path = str(tmp_path / "nonexistent_cert.json")
        manifest_path = str(tmp_path / "proof_manifest.json")
        # Create manifest but not cert
        with open(manifest_path, "w", encoding="utf-8") as f:
            json.dump(make_manifest(), f)
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_missing_manifest_exits_1(self, tmp_path):
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()
        cert = build_cert(manifest_hash)
        cert_path = str(tmp_path / "formal_certificate.json")
        manifest_path = str(tmp_path / "nonexistent_manifest.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0


class TestManifestHashVerification:
    def test_correct_manifest_hash_passes(self, tmp_path, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        # Should not raise SystemExit
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "signature is valid" in captured.out.lower()

    def test_tampered_manifest_exits(self, tmp_path):
        manifest = make_manifest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode()).hexdigest()
        cert = build_cert(manifest_hash)

        cert_path = str(tmp_path / "formal_certificate.json")
        manifest_path = str(tmp_path / "proof_manifest.json")

        # Put correct manifest hash in cert but different content in file
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)
        with open(manifest_path, "w", encoding="utf-8") as f:
            f.write('{"theorems": []}')  # different content

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0


class TestTheoremChecking:
    def test_no_sorries_passes(self, capsys):
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.Foo",
                    "file": "F.lean",
                    "status": "proven",
                    "checksum": "x",
                },
                {
                    "name": "UALBF.Bar",
                    "file": "F.lean",
                    "status": "proven",
                    "checksum": "y",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "0 sorries" in captured.out

    def test_sorry_theorem_exits(self, tmp_path):
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.Foo",
                    "file": "F.lean",
                    "status": "proven",
                    "checksum": "x",
                },
                {
                    "name": "UALBF.BrokenTheorem",
                    "file": "B.lean",
                    "status": "sorry",
                    "checksum": "z",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_axiom_theorem_exits(self, tmp_path):
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.SomeAxiom",
                    "file": "A.lean",
                    "status": "axiom",
                    "checksum": "a",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_allowed_axiom_rust_is_prime_sound_passes(self, capsys):
        """UALBF.FFI.rust_is_prime_sound is no longer whitelisted, so this should fail."""
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.FFI.rust_is_prime_sound",
                    "file": "FFI.lean",
                    "status": "axiom",
                    "checksum": "allowed",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        # Should exit due to zero-axiom policy

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_multiple_sorries_all_reported(self, tmp_path, capsys):
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.Foo",
                    "file": "F.lean",
                    "status": "sorry",
                    "checksum": "a",
                },
                {
                    "name": "UALBF.Bar",
                    "file": "B.lean",
                    "status": "sorry",
                    "checksum": "b",
                },
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        with pytest.raises(SystemExit):
            verify_certificate(cert_path, manifest_path)

    def test_empty_theorems_list_passes(self, capsys):
        manifest = make_manifest([])
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "0 sorries" in captured.out

    def test_proof_file_modification_triggers_failure(self):
        """
        Verify that modifying a proof file's content triggers a verification failure.
        """
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.Foo",
                    "file": "F.lean",
                    "status": "proven",
                    "checksum": "x",
                }
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)

        # Manifest is written and verified initially
        verify_certificate(cert_path, manifest_path)

        # Now modify the physical theorem/proof file
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        file_path = os.path.join(manifest_dir, "F.lean")

        # Confirm file exists and then write modified content
        assert os.path.exists(file_path)
        with open(file_path, "wb") as f:
            f.write(b"modified theorem content")

        # Verify that checking again fails because of checksum mismatch
        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0

    def test_admit_tactic_triggers_failure(self):
        """
        Verify that detecting an 'admit' tactic in a proof file triggers a verification failure.
        """
        manifest = make_manifest(
            [
                {
                    "name": "UALBF.AdmitProof",
                    "file": "A.lean",
                    "status": "proven",
                    "checksum": "x",
                }
            ]
        )
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        file_path = os.path.join(manifest_dir, "A.lean")

        assert os.path.exists(file_path)
        with open(file_path, "wb") as f:
            f.write(b"theorem foo : True := by\n  admit\n")

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code != 0


class TestManifestSecurityValidation:
    def test_missing_manifest_raises_error(self, tmp_path):
        """If manifest file is missing, validation raises error."""
        manifest = make_manifest()
        cert = build_cert("dummy_manifest_hash")
        cert_path, manifest_path = write_files(manifest, cert)

        # Set environment variable to a non-existent file
        os.environ["UALBF_PROOF_MANIFEST"] = os.path.join(
            str(tmp_path), "non_existent_manifest.json"
        )
        try:
            with pytest.raises(CertificateValidationError) as exc_info:
                load_and_validate_cert(cert_path)
            err_msg = str(exc_info.value)
            assert "Failed to retrieve runtime manifest" in err_msg
        finally:
            os.environ.pop("UALBF_PROOF_MANIFEST", None)

    def test_manifest_hash_mismatch_raises_error(self, tmp_path):
        """If manifest hash is mismatched, validation raises error."""
        manifest = make_manifest()
        cert = build_cert("dummy_manifest_hash")
        cert_path, manifest_path = write_files(manifest, cert)

        # Tamper with manifest file content so its hash changes
        with open(manifest_path, "w") as f:
            f.write(
                json.dumps(
                    {
                        "theorems": [],
                        "proof_files": [],
                        "bounds_manifest_hash": "dummy",
                    }
                )
            )

        os.environ["UALBF_PROOF_MANIFEST"] = manifest_path
        try:
            with pytest.raises(CertificateValidationError) as exc_info:
                load_and_validate_cert(cert_path)
            assert "Manifest hash mismatch" in str(exc_info.value)
        finally:
            os.environ.pop("UALBF_PROOF_MANIFEST", None)


class TestAllowMissingSourcesOverride:
    def test_missing_proof_file_fails_without_override(self, tmp_path):
        manifest = {
            "theorems": [
                {
                    "name": "UALBF.Pure.Arithmetic.foo",
                    "file": "UALBF/Pure/MissingProof.lean",
                    "status": "proven",
                    "checksum": "abc12345",
                }
            ],
            "proof_files": [
                {
                    "file": "UALBF/Pure/MissingProof.lean",
                    "checksum": "abc12345",
                }
            ],
        }

        cert_path, manifest_path = write_files(manifest, build_cert("placeholder"))

        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        missing_file = os.path.join(manifest_dir, "UALBF/Pure/MissingProof.lean")
        if os.path.exists(missing_file):
            os.remove(missing_file)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path, allow_missing_sources=False)
        assert exc_info.value.code == 1

    def test_missing_proof_file_passes_with_allow_missing_sources_flag(
        self, tmp_path, capsys, monkeypatch
    ):
        monkeypatch.delenv("UALBF_ALLOW_MISSING_SOURCES", raising=False)
        manifest = {
            "theorems": [],
            "proof_files": [
                {
                    "file": "UALBF/Pure/MissingProof.lean",
                    "checksum": "abc12345",
                }
            ],
        }

        cert_path, manifest_path = write_files(manifest, build_cert("placeholder"))

        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        missing_file = os.path.join(manifest_dir, "UALBF/Pure/MissingProof.lean")
        if os.path.exists(missing_file):
            os.remove(missing_file)

        cert = verify_certificate(cert_path, manifest_path, allow_missing_sources=True)
        assert cert is not None

        captured = capsys.readouterr()
        assert "SOURCE-LESS VERIFICATION OVERRIDE ACTIVE" in captured.out
        assert "Physical source files are missing" in captured.out

    def test_missing_proof_file_passes_with_env_var(
        self, tmp_path, capsys, monkeypatch
    ):
        monkeypatch.setenv("UALBF_ALLOW_MISSING_SOURCES", "1")
        manifest = {
            "theorems": [],
            "proof_files": [
                {
                    "file": "UALBF/Pure/MissingProof.lean",
                    "checksum": "abc12345",
                }
            ],
        }

        cert_path, manifest_path = write_files(manifest, build_cert("placeholder"))

        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        missing_file = os.path.join(manifest_dir, "UALBF/Pure/MissingProof.lean")
        if os.path.exists(missing_file):
            os.remove(missing_file)

        cert = verify_certificate(cert_path, manifest_path)
        assert cert is not None

        captured = capsys.readouterr()
        assert "SOURCE-LESS VERIFICATION OVERRIDE ACTIVE" in captured.out


class TestLogicHashMismatch:
    def test_logic_hash_mismatch_fatal_by_default(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", verified_logic_hash="expected_hash_123")
        cert_path, manifest_path = write_files(manifest, cert)

        with mock.patch("cert_util.hash_tcb", return_value="computed_different_hash"):
            with pytest.raises(SystemExit) as exc_info:
                verify_certificate(cert_path, manifest_path)
            assert exc_info.value.code == 1

        captured = capsys.readouterr()
        assert "Manifest/Logic hash mismatch!" in captured.err

    def test_logic_hash_mismatch_allowed_via_cli_flag(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", verified_logic_hash="expected_hash_123")
        cert_path, manifest_path = write_files(manifest, cert)

        with mock.patch("cert_util.hash_tcb", return_value="computed_different_hash"):
            verify_certificate(cert_path, manifest_path, allow_logic_mismatch=True)

        captured = capsys.readouterr()
        assert "WARNING: Manifest/Logic hash mismatch!" in captured.out

    def test_logic_hash_mismatch_allowed_via_env_var(self, monkeypatch, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", verified_logic_hash="expected_hash_123")
        cert_path, manifest_path = write_files(manifest, cert)

        monkeypatch.setenv("UALBF_ALLOW_LOGIC_MISMATCH", "1")
        with mock.patch("cert_util.hash_tcb", return_value="computed_different_hash"):
            verify_certificate(cert_path, manifest_path)

        captured = capsys.readouterr()
        assert "WARNING: Manifest/Logic hash mismatch!" in captured.out

    def test_cross_language_bindings_file_tamper_rejected_and_overridable(self, capsys):
        manifest = make_manifest()
        target_rel = "rust-engine/src/pruning_dispatch.rs"
        manifest["cross_language_bindings"] = [
            {
                "section": "1. Pruning Starvation Logic",
                "file_checksums": {target_rel: "0" * 64},
            }
        ]
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "Cross-language binding file checksum mismatch" in captured.err

        verify_certificate(cert_path, manifest_path, allow_logic_mismatch=True)
        captured = capsys.readouterr()
        assert "WARNING: Cross-language binding file checksum mismatch" in captured.out

    def test_tcb_files_manifest_tamper_rejected_and_overridable(self, capsys):
        manifest = make_manifest()
        manifest["tcb_files"] = [
            {
                "file": "rust-engine/src/obstruction.rs",
                "checksum": "f" * 64,
            }
        ]
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "TCB file checksum mismatch" in captured.err

        verify_certificate(cert_path, manifest_path, allow_logic_mismatch=True)
        captured = capsys.readouterr()
        assert "WARNING: TCB file checksum mismatch" in captured.out

    def test_tcb_files_certificate_tamper_rejected_and_overridable(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["tcb_files"] = [
            {
                "file": "rust-engine/src/obstruction.rs",
                "checksum": "e" * 64,
            }
        ]
        cert_path, manifest_path = write_files(manifest, cert)

        with pytest.raises(SystemExit) as exc_info:
            verify_certificate(cert_path, manifest_path)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "TCB file checksum mismatch" in captured.err

        verify_certificate(cert_path, manifest_path, allow_logic_mismatch=True)
        captured = capsys.readouterr()
        assert "WARNING: TCB file checksum mismatch" in captured.out
