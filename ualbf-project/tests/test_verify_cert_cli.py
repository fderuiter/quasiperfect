"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures  # noqa: F401
import hashlib
import json
import os
import subprocess
import sys
import tempfile  # noqa: F401
from unittest import mock  # noqa: F401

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
from cert_util import (  # noqa: F401
    CertificateValidationError,
    load_and_validate_cert,
)
from verify_cert import (  # noqa: F401
    check_continuity,
    verify_certificate,
    verify_telemetry_paths,
    verify_trace_file,
)


class TestBoundOutput:
    def test_bound_printed_correctly(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", target_min_log10=35, target_max_log10=37)
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "10^35" in captured.out
        assert "10^37" in captured.out

    def test_custom_bounds_printed(self, capsys):
        manifest = make_manifest()
        cert = build_cert("placeholder", target_min_log10=10, target_max_log10=20)
        cert_path, manifest_path = write_files(manifest, cert)
        verify_certificate(cert_path, manifest_path)
        captured = capsys.readouterr()
        assert "10^10" in captured.out
        assert "10^20" in captured.out


class TestCandidateCertificateDiscovery:
    def test_discover_candidate_certificates_helper(self, tmp_path):
        from verify_cert import discover_candidate_certificates

        (tmp_path / "meta_certificate.json").write_text("{}")
        (tmp_path / "certificate_node1.json").write_text("{}")
        (tmp_path / "custom_cert.json").write_text("{}")
        (tmp_path / "proof_manifest.json").write_text("{}")
        (tmp_path / "unrelated.txt").write_text("hello")

        candidates = discover_candidate_certificates(str(tmp_path))
        assert candidates == [
            "certificate_node1.json",
            "custom_cert.json",
            "meta_certificate.json",
        ]
        assert "proof_manifest.json" not in candidates

    def test_cli_auto_discover_single_candidate(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        manifest = make_manifest()
        cert = build_cert("placeholder")

        bounds_content = b'{"dummy": "bounds"}'
        (tmp_path / "bounds_manifest.json").write_bytes(bounds_content)
        write_mock_manifest_files(str(tmp_path), manifest)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()
        manifest_content = json.dumps(manifest)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
        cert["manifest_hash"] = manifest_hash

        trace_line = (
            json.dumps(
                {
                    "work_unit_id": 0,
                    "step_index": 0,
                    "reason": "target_bound",
                    "event_kind": "prune",
                    "verification_status": f"lean: {manifest['theorems'][0]['name']}",
                    "n_l": "100",
                    "s_l": "100",
                    "factors": [3],
                }
            )
            + "\n"
        )
        (tmp_path / "trace.jsonl").write_text(trace_line, encoding="utf-8")
        trace_hash = hashlib.sha256(trace_line.encode("utf-8")).hexdigest()
        cert["telemetry"]["trace_hash"] = trace_hash

        tel = cert["telemetry"]
        map_obj = {
            "manifest_hash": manifest_hash,
            "verified_logic_hash": cert["verified_logic_hash"],
            "total_branches_searched": tel["total_branches_searched"],
            "target_min_log10": tel.get("target_min_log10", 35),
            "target_max_log10": tel["target_max_log10"],
            "trace_hash": trace_hash,
            "factorization_depth": tel.get("factorization_depth", 0),
            "math_interruptions": tel["math_interruptions"],
        }
        if "path_ranges" in tel:
            map_obj["path_ranges"] = tel["path_ranges"]
        payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
        pub_hex, sig_hex = sign_payload(payload)
        cert["signature"] = sig_hex
        cert["public_key"] = pub_hex

        (tmp_path / "meta_certificate.json").write_text(json.dumps(cert))
        (tmp_path / "proof_manifest.json").write_text(manifest_content)

        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

        proc = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--allow-missing-sources",
                "--allow-logic-mismatch",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )

        assert proc.returncode == 0, (
            f"Process failed with stderr:\n{proc.stderr}\nstdout:\n{proc.stdout}"
        )
        assert (
            "Notice: Default certificate 'formal_certificate.json' not found."
            in proc.stdout
        )
        assert (
            "Auto-discovered candidate certificate: 'meta_certificate.json'"
            in proc.stdout
        )

    def test_cli_multiple_candidates_lists_and_shows_usage(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        (tmp_path / "cert1_cert.json").write_text("{}")
        (tmp_path / "cert2_cert.json").write_text("{}")

        proc = subprocess.run(
            [sys.executable, verify_cert_script],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )

        assert proc.returncode != 0
        assert (
            "ERROR: Default certificate 'formal_certificate.json' not found."
            in proc.stderr
        )
        assert (
            "Multiple candidate certificate files found in working directory:"
            in proc.stderr
        )
        assert "- cert1_cert.json" in proc.stderr
        assert "- cert2_cert.json" in proc.stderr
        assert "Usage: python3 verify_cert.py --cert <path_to_cert>" in proc.stderr

    def test_cli_zero_candidates_shows_diagnostic_and_help(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        proc = subprocess.run(
            [sys.executable, verify_cert_script],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )

        assert proc.returncode != 0
        assert (
            "ERROR: Default certificate 'formal_certificate.json' not found and no candidate certificate files exist"
            in proc.stderr
        )
        assert "Usage: python3 verify_cert.py --cert <path_to_cert>" in proc.stderr

    def test_cli_explicit_cert_bypasses_candidate_discovery(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        (tmp_path / "meta_certificate.json").write_text("{}")

        proc = subprocess.run(
            [sys.executable, verify_cert_script, "--cert", "custom_missing.json"],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
        )

        assert proc.returncode != 0
        assert "Auto-discovered candidate certificate" not in proc.stdout
        assert (
            "custom_missing.json" in proc.stdout or "custom_missing.json" in proc.stderr
        )


class TestCompleteIntervalBipartitionGating:
    """Tests that verify_cert.py accepts complete dynamic runs and rejects incomplete runs."""

    def test_complete_dynamic_interval_run_passes(self, capsys):
        """A run with sieve_limit=0, max_exponent=0, math_interruptions=0, bounds_exceeded=False passes."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"].update(
            {
                "sieve_limit": 0,
                "max_exponent": 0,
                "math_interruptions": 0,
                "bounds_exceeded": False,
            }
        )
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]
        try:
            verified = verify_certificate(cert_path, manifest_path)
            assert verified["telemetry"]["math_interruptions"] == 0
            assert verified["telemetry"]["bounds_exceeded"] is False
            captured = capsys.readouterr()
            assert "Complete interval bipartition search" in captured.out
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)

    def test_bounds_exceeded_true_is_rejected(self, capsys):
        """A certificate with bounds_exceeded=True must be rejected by verify_certificate."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"].update(
            {
                "sieve_limit": 0,
                "max_exponent": 0,
                "math_interruptions": 0,
                "bounds_exceeded": True,
            }
        )
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]
        try:
            with pytest.raises(SystemExit) as exc_info:
                verify_certificate(cert_path, manifest_path)
            assert exc_info.value.code == 1
            captured = capsys.readouterr()
            assert (
                "bounds_exceeded" in captured.out or "bounds_exceeded" in captured.err
            )
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)

    def test_nonzero_math_interruptions_is_rejected(self, capsys):
        """A certificate with math_interruptions > 0 must be rejected by verify_certificate."""
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert["telemetry"].update(
            {
                "sieve_limit": 0,
                "max_exponent": 0,
                "math_interruptions": 1,
                "bounds_exceeded": False,
            }
        )
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]
        try:
            with pytest.raises(SystemExit) as exc_info:
                verify_certificate(cert_path, manifest_path)
            assert exc_info.value.code == 1
            captured = capsys.readouterr()
            assert (
                "math_interruptions" in captured.out
                or "math_interruptions" in captured.err
                or "interruption" in captured.out.lower()
            )
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)

    @pytest.mark.parametrize(
        "sieve_limit, max_exponent",
        [(250000, 0), (0, 4), (250000, 4)],
    )
    def test_truncated_bounds_rejected_by_default_and_allowed_with_opt_in(
        self, capsys, sieve_limit, max_exponent
    ):
        """Non-zero sieve_limit or max_exponent must fail unless allow_truncated_bounds=True."""
        manifest = make_manifest()
        cert = build_cert(
            "placeholder",
            sieve_limit=sieve_limit,
            max_exponent=max_exponent,
        )
        cert_path, manifest_path = write_files(manifest, cert)
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = cert["public_key"]
        try:
            with pytest.raises(SystemExit) as exc_info:
                verify_certificate(cert_path, manifest_path)
            assert exc_info.value.code == 1
            captured = capsys.readouterr()
            assert "--allow-truncated-bounds" in captured.err

            verified = verify_certificate(
                cert_path, manifest_path, allow_truncated_bounds=True
            )
            assert verified["telemetry"]["sieve_limit"] == sieve_limit
            assert verified["telemetry"]["max_exponent"] == max_exponent
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)

    def test_require_sidecar_fails_when_digest_absent(self, capsys):
        from verify_cert import verify_sidecar_file

        cert = build_cert("placeholder")
        with pytest.raises(SystemExit) as exc_info:
            verify_sidecar_file(cert, "nonexistent_sidecar.log", require_sidecar=True)
        assert exc_info.value.code == 1
        captured = capsys.readouterr()
        assert "--require-sidecar" in captured.err


class TestAllowLogicMismatchEnvValidation:
    """Verify UALBF_ALLOW_LOGIC_MISMATCH is validated via env_manifest.json."""

    def test_invalid_env_var_fails_closed_in_cli_text_and_json_modes(self, tmp_path):
        verify_cert_script = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "verify_cert.py",
        )
        env = os.environ.copy()
        env["UALBF_ALLOW_LOGIC_MISMATCH"] = "notabool"

        proc_text = subprocess.run(
            [sys.executable, verify_cert_script, "--cert", str(tmp_path / "c.json")],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert proc_text.returncode == 1
        assert "UALBF_ALLOW_LOGIC_MISMATCH" in proc_text.stderr
        assert "notabool" in proc_text.stderr
        assert "Traceback" not in proc_text.stderr

        proc_json = subprocess.run(
            [
                sys.executable,
                verify_cert_script,
                "--cert",
                str(tmp_path / "c.json"),
                "--json",
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            env=env,
        )
        assert proc_json.returncode == 2
        payload = json.loads(proc_json.stdout)
        assert payload["status"] == "error"
        assert payload["exit_code"] == 2
        assert payload["error_code"] == "config_error"
        assert "UALBF_ALLOW_LOGIC_MISMATCH" in payload["message"]

    def test_invalid_env_var_raises_cli_input_error_in_library_functions(
        self, tmp_path, monkeypatch
    ):
        import cli_util
        from verify_cert import (
            build_verified_manifest_context,
            verify_meta_certificate,
        )

        monkeypatch.setenv("UALBF_ALLOW_LOGIC_MISMATCH", "notabool")
        manifest = make_manifest()
        cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, cert)

        with pytest.raises(cli_util.CLIInputError) as cert_exc:
            verify_certificate(cert_path, manifest_path)
        assert cert_exc.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert "UALBF_ALLOW_LOGIC_MISMATCH" in cert_exc.value.message

        with pytest.raises(cli_util.CLIInputError) as meta_exc:
            verify_meta_certificate({"node_certificates": []}, manifest_path)
        assert meta_exc.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert "UALBF_ALLOW_LOGIC_MISMATCH" in meta_exc.value.message

        with pytest.raises(cli_util.CLIInputError) as manifest_exc:
            build_verified_manifest_context(manifest_path, allow_missing_sources=True)
        assert manifest_exc.value.exit_code == cli_util.EXIT_CONFIG_ERROR
        assert "UALBF_ALLOW_LOGIC_MISMATCH" in manifest_exc.value.message
