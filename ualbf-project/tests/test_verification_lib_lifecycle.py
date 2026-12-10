import json
import subprocess
import sys
from pathlib import Path
from unittest import mock

import pytest

import auditor
import cert_util
import ingest_cert
import verify_cert

PROJECT_DIR = Path(__file__).resolve().parent.parent
PAPER_DIR = PROJECT_DIR / "paper"


class TestMakefileExtensionLifecycle:
    def test_make_help_lists_verification_lib(self):
        res = subprocess.run(
            ["make", "-C", str(PROJECT_DIR), "help"],
            capture_output=True,
            text=True,
            check=True,
        )
        lines = [line for line in res.stdout.splitlines() if "verification-lib" in line]
        assert lines, f"verification-lib not found in `make help` output:\n{res.stdout}"
        assert "extension" in lines[0].lower() or "verification_lib" in lines[0].lower()

    def test_makefile_targets_and_guardrails(self):
        makefile_text = (PROJECT_DIR / "Makefile").read_text(encoding="utf-8")
        assert "audit: verification-lib ##" in makefile_text or (
            "AUDIT_DEPS := $(if $(AUDIT_IS_TARGETED),,verification-lib)"
            in makefile_text
            and "audit: $(AUDIT_DEPS) ##" in makefile_text
        )
        assert "verification-lib: ##" in makefile_text
        non_cache_swallows = [
            line
            for line in makefile_text.splitlines()
            if "|| true" in line and "lake exe cache get" not in line
        ]
        assert not non_cache_swallows, (
            f"Unexpected '|| true' in Makefile: {non_cache_swallows}"
        )
        assert "rm -f ./verification_lib.so" in makefile_text
        assert "cd verification-lib && cargo clean" in makefile_text


class TestCentralizedLoaderDiagnostics:
    def test_require_verification_lib_missing_module(self, monkeypatch):
        missing_exc = ModuleNotFoundError(
            "No module named 'verification_lib'", name="verification_lib"
        )
        monkeypatch.setattr(cert_util, "_has_verification_lib", False)
        monkeypatch.setattr(cert_util, "_verification_lib_missing", True)
        monkeypatch.setattr(cert_util, "_verification_lib_load_error", missing_exc)
        monkeypatch.setattr(cert_util, "_verification_lib_module", None)

        with pytest.raises(ImportError) as exc_info:
            cert_util.require_verification_lib()

        msg = str(exc_info.value)
        assert "Native verification_lib not found" in msg
        assert "No module named 'verification_lib'" in msg
        assert "make -C ualbf-project verification-lib" in msg
        assert exc_info.value.__cause__ is missing_exc

    def test_require_verification_lib_abi_or_oserror(self, monkeypatch):
        abi_exc = OSError("libpython3.11.so.1.0: cannot open shared object file")
        monkeypatch.setattr(cert_util, "_has_verification_lib", False)
        monkeypatch.setattr(cert_util, "_verification_lib_missing", False)
        monkeypatch.setattr(cert_util, "_verification_lib_load_error", abi_exc)
        monkeypatch.setattr(cert_util, "_verification_lib_module", None)

        with pytest.raises(ImportError) as exc_info:
            cert_util.require_verification_lib()

        msg = str(exc_info.value)
        assert "Native verification_lib failed to load" in msg
        assert "OSError" in msg
        assert "libpython3.11.so.1.0" in msg
        assert "make -C ualbf-project verification-lib" in msg
        assert "not found" not in msg
        assert exc_info.value.__cause__ is abi_exc

    def test_reload_verification_lib_surfaces_corrupt_binary_error(
        self, tmp_path, monkeypatch
    ):
        corrupt_so = tmp_path / "verification_lib.so"
        corrupt_so.write_bytes(b"not a valid ELF shared library")

        orig_has = cert_util._has_verification_lib
        orig_missing = cert_util._verification_lib_missing
        orig_err = cert_util._verification_lib_load_error
        orig_mod = cert_util._verification_lib_module
        orig_hash_tcb = cert_util.hash_tcb
        orig_hash_ext = cert_util.hash_extension_tcb
        orig_check_path = cert_util.check_path_continuity
        orig_sys_path = list(sys.path)

        try:
            monkeypatch.setattr(sys, "path", [str(tmp_path)])
            loaded = cert_util.reload_verification_lib(tmp_path)
            assert loaded is False
            assert cert_util._has_verification_lib is False
            assert cert_util._verification_lib_missing is False
            assert isinstance(
                cert_util._verification_lib_load_error, (ImportError, OSError)
            )

            with pytest.raises(ImportError) as exc_info:
                cert_util.require_verification_lib()
            msg = str(exc_info.value)
            assert "Native verification_lib failed to load" in msg
            assert "make -C ualbf-project verification-lib" in msg
            assert "not found" not in msg
        finally:
            sys.path[:] = orig_sys_path
            cert_util._has_verification_lib = orig_has
            cert_util._verification_lib_missing = orig_missing
            cert_util._verification_lib_load_error = orig_err
            cert_util._verification_lib_module = orig_mod
            cert_util.hash_tcb = orig_hash_tcb
            cert_util.hash_extension_tcb = orig_hash_ext
            cert_util.check_path_continuity = orig_check_path

    def test_consistent_recovery_instructions_across_entrypoints(
        self, tmp_path, monkeypatch, capsys
    ):
        abi_exc = ImportError("dynamic module does not define PyInit_verification_lib")
        monkeypatch.setattr(cert_util, "_has_verification_lib", False)
        monkeypatch.setattr(cert_util, "_verification_lib_missing", False)
        monkeypatch.setattr(cert_util, "_verification_lib_load_error", abi_exc)
        monkeypatch.setattr(cert_util, "_verification_lib_module", None)

        cert_file = tmp_path / "cert.json"
        cert_file.write_text("{}", encoding="utf-8")

        with pytest.raises(ImportError) as load_exc:
            cert_util.load_and_validate_cert(str(cert_file), trusted_public_key="aa")
        expected_msg = str(load_exc.value)
        assert "PyInit_verification_lib" in expected_msg
        assert "make -C ualbf-project verification-lib" in expected_msg

        with pytest.raises(SystemExit) as verify_exit:
            verify_cert.verify_telemetry_paths(
                [{"telemetry": {"path_ranges": [], "math_interruptions": 0}}]
            )
        assert verify_exit.value.code == 1
        verify_out = capsys.readouterr().out
        assert expected_msg in verify_out

        with pytest.raises(ImportError) as ingest_exc:
            ingest_cert.check_manifest(str(tmp_path / "missing_manifest.json"))
        assert expected_msg in str(ingest_exc.value)

        with pytest.raises(SystemExit) as ingest_exit:
            ingest_cert.main(manifest_path=str(tmp_path / "missing_manifest.json"))
        assert ingest_exit.value.code == 1
        ingest_err = capsys.readouterr().err
        assert expected_msg in ingest_err


class TestAuditorEnsureVerificationLib:
    def test_ensure_verification_lib_builds_with_python_signing_and_stages_so(
        self, tmp_path, monkeypatch
    ):
        (tmp_path / "Cargo.toml").write_text("[workspace]\n", encoding="utf-8")
        recorded_calls = []

        def fake_run(cmd, *args, **kwargs):
            recorded_calls.append((cmd, kwargs))
            rel_target = tmp_path / "target" / "release"
            rel_target.mkdir(parents=True, exist_ok=True)
            (rel_target / "libverification_lib.so").write_bytes(b"fake-so-bytes")
            (rel_target / "verification_cli").write_bytes(b"fake-cli-bytes")
            return mock.Mock(returncode=0)

        monkeypatch.setattr(auditor, "get_repo_root", lambda: str(tmp_path))
        monkeypatch.setattr(auditor.subprocess, "run", fake_run)
        monkeypatch.setattr(cert_util, "_has_verification_lib", True)

        auditor.ensure_verification_lib()

        assert len(recorded_calls) == 1
        cmd, kwargs = recorded_calls[0]
        assert "--features" in cmd
        feat_idx = cmd.index("--features")
        assert cmd[feat_idx + 1] == "python,signing,cli"
        assert kwargs.get("check") is True

        staged_so = tmp_path / "verification_lib.so"
        assert staged_so.is_file()
        assert staged_so.read_bytes() == b"fake-so-bytes"

    def test_ensure_verification_lib_raises_on_cargo_failure(
        self, tmp_path, monkeypatch
    ):
        (tmp_path / "Cargo.toml").write_text("[workspace]\n", encoding="utf-8")

        def failing_run(cmd, *args, **kwargs):
            assert kwargs.get("check") is True
            raise subprocess.CalledProcessError(returncode=101, cmd=cmd)

        monkeypatch.setattr(auditor, "get_repo_root", lambda: str(tmp_path))
        monkeypatch.setattr(auditor.subprocess, "run", failing_run)

        with pytest.raises(subprocess.CalledProcessError) as exc_info:
            auditor.ensure_verification_lib()
        assert exc_info.value.returncode == 101

    def test_generate_manifest_invokes_ensure_verification_lib_without_lean(
        self, tmp_path, monkeypatch
    ):
        (tmp_path / "lean4-proofs").mkdir()
        (tmp_path / "rust-engine" / "src").mkdir(parents=True)
        (tmp_path / "bounds_manifest.json").write_text(
            json.dumps(
                {
                    "omega_bounds": {
                        "prasad_sunitha": {
                            "proof_bound": 10,
                            "engine_justified_gap": 0,
                            "is_axiomatic": False,
                        },
                        "hagis1982": {
                            "proof_bound": 10,
                            "engine_justified_gap": 0,
                            "is_axiomatic": False,
                        },
                    },
                    "search_bounds": {
                        "target_min_log10": {"value": 35, "is_axiomatic": False},
                        "target_max_log10": {"value": 37, "is_axiomatic": False},
                        "sieve_limit": {"value": 1000, "is_axiomatic": False},
                        "max_exponent": {"value": 4, "is_axiomatic": False},
                        "prefix_stop_threshold": {"value": 100, "is_axiomatic": False},
                        "pollard_rho": {
                            "iteration_limit": 100,
                            "batch_size": 10,
                            "is_axiomatic": False,
                        },
                        "raycast": {
                            "chunk_size": 10,
                            "is_axiomatic": False,
                        },
                    },
                    "euler_ceiling": {"num": 2, "den": 1, "is_axiomatic": False},
                    "overflow_threshold": {"num": 2, "den": 1, "is_axiomatic": False},
                }
            ),
            encoding="utf-8",
        )

        ensure_called = []

        def fake_ensure():
            ensure_called.append(True)

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(auditor, "check_lean_environment", lambda: False)
        monkeypatch.setattr(auditor, "ensure_verification_lib", fake_ensure)
        monkeypatch.setattr(auditor, "check_documentation", lambda *a, **kw: True)
        monkeypatch.setattr(auditor, "check_imports", lambda *a, **kw: True)
        monkeypatch.setattr(
            auditor.subprocess,
            "run",
            lambda *a, **kw: mock.Mock(returncode=0, stdout="a" * 64 + "\n", stderr=""),
        )

        with pytest.raises(SystemExit) as exc_info:
            auditor._generate_manifest_impl()

        assert exc_info.value.code == 1
        assert ensure_called == [True]
