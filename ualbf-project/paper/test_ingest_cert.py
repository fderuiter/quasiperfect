"""Tests for the ingest_cert.py telemetry ingestion script.

Covers:
  - Missing cert file fatal error handling
  - Duplicate LaTeX macro collision detection
  - Proof manifest status gates (unverified, unproven theorems)
  - Deprecated bypass flags
"""

import contextlib
import hashlib
import importlib
import io
import json
import os
import subprocess
import sys
import tempfile
import time
import types
import unittest
from typing import Any
from unittest import mock

with contextlib.suppress(ImportError):
    importlib.import_module("verification_lib")

import contextlib

import cert_util
import hash_util
import ingest_cert

paper_dir = os.path.dirname(os.path.abspath(__file__))
_scripts_dir = os.path.join(os.path.dirname(paper_dir), "scripts")
if _scripts_dir not in sys.path:
    sys.path.insert(0, _scripts_dir)

import validate_paper  # noqa: E402

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _minimal_euler_ceiling() -> dict[str, Any]:
    return {
        "num": 20067,
        "den": 10000,
        "div_5_coprime_3": {"num": 20067, "den": 10000},
        "div_3": {"num": 20092, "den": 10000},
    }


def _minimal_cert(
    manifest_hash=None,
    verified_logic_hash=None,
    extra_telemetry=None,
    commit_hash=None,
):
    """Return an Ed25519-signed test certificate dict accepted by ingest_cert.py."""
    if manifest_hash is None:
        manifest_hash = (
            "fd91aafa6031fa4a084064097548449b4cca658d991183d2817115dc0c51233b"
        )
    if verified_logic_hash is None:
        if cert_util._has_verification_lib and cert_util.hash_tcb:
            try:
                verified_logic_hash = cert_util.hash_tcb(ingest_cert.project_root)
            except Exception:
                verified_logic_hash = "1234567890abcdef1234567890abcdef"
        else:
            verified_logic_hash = "1234567890abcdef1234567890abcdef"
    if commit_hash is None:
        try:
            import subprocess

            commit_hash = subprocess.check_output(
                ["git", "rev-parse", "HEAD"],
                cwd=ingest_cert.project_root,
                text=True,
                stderr=subprocess.DEVNULL,
            ).strip()
        except Exception:
            commit_hash = "unknown"

    tel = {
        "phase1_execution_time_ms": 100,
        "phase2_execution_time_ms": 5000,
        "total_branches_searched": 1000,
        "abundance_pruned": 200,
        "raycast_pruned": 0,
        "target_min_log10": 35,
        "target_max_log10": 37,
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

    payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
    if cert_util._HAS_CRYPTOGRAPHY and cert_util.Ed25519PrivateKey is not None:
        priv = cert_util.Ed25519PrivateKey.generate()
        pub_hex = (
            priv.public_key()
            .public_bytes(cert_util.Encoding.Raw, cert_util.PublicFormat.Raw)
            .hex()
        )
        sig_hex = priv.sign(payload.encode("utf-8")).hex()
    else:
        pub_hex, sig_hex = cert_util._ed25519_generate_and_sign(payload.encode("utf-8"))

    os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex

    return {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": sig_hex,
        "commit_hash": commit_hash,
        "engine_version": "1.0.0",
        "telemetry": tel,
    }


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


class TestIngestCertMissingFile(unittest.TestCase):
    """Test that missing cert file raises a fatal error."""

    def test_missing_cert_raises_error(self):
        """When the cert file does not exist, ingest_cert.py must exit with a non-zero code."""
        with tempfile.TemporaryDirectory() as tmp_dir:
            missing_path = os.path.join(tmp_dir, "no_cert.json")

            orig_env = os.environ.get("UALBF_CERT_PATH")

            # Mock verification_lib
            mock_verif: Any = types.ModuleType("verification_lib")
            mock_verif.validate_certificate = lambda x: x
            mock_verif.hash_tcb = lambda: "tcb_hash"
            mock_verif.hash_extension_tcb = lambda: "ext_hash"
            mock_verif.check_path_continuity = lambda x: "{}"
            orig_verif = sys.modules.get("verification_lib")
            sys.modules["verification_lib"] = mock_verif
            try:
                os.environ["UALBF_CERT_PATH"] = missing_path

                with self.assertRaises(SystemExit) as cm:
                    ingest_cert.main(cert_path=missing_path, output_dir=tmp_dir)
                self.assertEqual(cm.exception.code, 1)
            finally:
                if orig_verif is not None:
                    sys.modules["verification_lib"] = orig_verif
                else:
                    sys.modules.pop("verification_lib", None)
                    with contextlib.suppress(ImportError):
                        importlib.import_module("verification_lib")
                if orig_env is None:
                    os.environ.pop("UALBF_CERT_PATH", None)
                else:
                    os.environ["UALBF_CERT_PATH"] = orig_env


class TestCollisionDetection(unittest.TestCase):
    def test_duplicate_macro_halts_execution(self):
        """When duplicate macros are generated, the script exits without writing telemetry.tex"""
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.mkdir(paper_dir)

            bounds_path = os.path.join(root_dir, "bounds_manifest.json")
            with open(bounds_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "omega_bounds": {
                            "prasad_sunitha": {
                                "proof_bound": 16,
                                "engine_justified_gap": 0,
                            },
                            "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
                        },
                        "euler_ceiling": _minimal_euler_ceiling(),
                        "search_bounds": {
                            "target_min_log10": {"value": 35},
                            "target_max_log10": {"value": 37},
                        },
                    },
                    f,
                )

            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "theorems": [
                            {
                                "name": "fermat_3",
                                "status": "Verified",
                                "checksum": "abc",
                            },
                            {
                                "name": "fermat.3",
                                "status": "Verified",
                                "checksum": "def",
                            },
                        ]
                    },
                    f,
                )

            cert_path = os.path.join(paper_dir, "cert.json")
            with open(cert_path, "w", encoding="utf-8") as f:
                json.dump(_minimal_cert(), f)

            orig_env = os.environ.get("UALBF_CERT_PATH")

            mock_verif: Any = types.ModuleType("verification_lib")
            mock_verif.validate_certificate = lambda x: x
            mock_verif.hash_tcb = lambda: "tcb_hash"
            mock_verif.hash_extension_tcb = lambda: "ext_hash"
            mock_verif.check_path_continuity = lambda x: "{}"
            orig_verif = sys.modules.get("verification_lib")
            orig_cert = sys.modules.get("cert_util")
            sys.modules["verification_lib"] = mock_verif

            try:
                os.environ["UALBF_CERT_PATH"] = cert_path

                captured_err = io.StringIO()
                sys.stderr = captured_err

                with (
                    mock.patch(
                        "cert_util.load_and_validate_cert",
                        side_effect=lambda p: json.load(open(p)),
                    ),
                    self.assertRaises(SystemExit) as cm,
                ):
                    ingest_cert.main(
                        cert_path=cert_path,
                        manifest_path=manifest_path,
                        bounds_path=bounds_path,
                        output_dir=paper_dir,
                    )

                self.assertEqual(cm.exception.code, 1)

                output = captured_err.getvalue()
                self.assertIn("Duplicate LaTeX macro name", output)
                self.assertIn("fermat_3", output)
                self.assertIn("fermat.3", output)

                self.assertFalse(
                    os.path.exists(os.path.join(paper_dir, "telemetry.tex"))
                )
            finally:
                sys.stderr = sys.__stderr__
                if orig_verif is not None:
                    sys.modules["verification_lib"] = orig_verif
                else:
                    sys.modules.pop("verification_lib", None)
                    with contextlib.suppress(ImportError):
                        importlib.import_module("verification_lib")
                if orig_env is None:
                    os.environ.pop("UALBF_CERT_PATH", None)
                else:
                    os.environ["UALBF_CERT_PATH"] = orig_env
                if orig_cert is not None:
                    sys.modules["cert_util"] = orig_cert
                else:
                    sys.modules.pop("cert_util", None)


class TestManifestStatusGate(unittest.TestCase):
    def _run_ingest_script(self, root_dir, paper_dir, env_vars=None):
        bounds_path = os.path.join(root_dir, "bounds_manifest.json")
        manifest_path = os.path.join(root_dir, "proof_manifest.json")
        cert_path = os.path.join(paper_dir, "cert.json")

        mbytes = cert_util.BoundedJSONLoader().read_file_bytes(manifest_path)
        mhash = hash_util.hash_bytes(mbytes)

        if not os.path.exists(cert_path):
            with open(cert_path, "w", encoding="utf-8") as f:
                json.dump(_minimal_cert(manifest_hash=mhash), f)

        orig_env = os.environ.copy()

        mock_verif: Any = types.ModuleType("verification_lib")
        mock_verif.validate_certificate = lambda x: json.loads(x)
        mock_verif.hash_tcb = lambda: "tcb_hash"
        mock_verif.hash_extension_tcb = lambda: "ext_hash"
        mock_verif.check_path_continuity = lambda x: "{}"
        orig_verif = sys.modules.get("verification_lib")
        sys.modules["verification_lib"] = mock_verif

        try:
            os.environ.pop("UALBF_PROOF_MANIFEST", None)
            os.environ["UALBF_CERT_PATH"] = cert_path
            if env_vars:
                os.environ.update(env_vars)

            captured_err = io.StringIO()
            sys.stderr = captured_err

            with (
                mock.patch(
                    "cert_util.load_and_validate_cert",
                    side_effect=lambda p: json.load(open(p)),
                ),
                self.assertRaises(SystemExit) as cm,
            ):
                ingest_cert.main(
                    cert_path=cert_path,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=paper_dir,
                )

            return cm.exception.code, captured_err.getvalue()
        finally:
            sys.stderr = sys.__stderr__
            if orig_verif is not None:
                sys.modules["verification_lib"] = orig_verif
            else:
                sys.modules.pop("verification_lib", None)
                with contextlib.suppress(ImportError):
                    importlib.import_module("verification_lib")
            os.environ.clear()
            os.environ.update(orig_env)

    def _setup_environment(self, root_dir, theorems_status, manifest_status=None):
        paper_dir = os.path.join(root_dir, "paper")
        os.makedirs(paper_dir, exist_ok=True)

        with open(
            os.path.join(root_dir, "bounds_manifest.json"), "w", encoding="utf-8"
        ) as f:
            json.dump(
                {
                    "omega_bounds": {
                        "prasad_sunitha": {
                            "proof_bound": 16,
                            "engine_justified_gap": 0,
                        },
                        "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
                    },
                    "euler_ceiling": _minimal_euler_ceiling(),
                    "search_bounds": {
                        "target_min_log10": {"value": 35},
                        "target_max_log10": {"value": 37},
                    },
                },
                f,
            )

        manifest_data = {
            "theorems": [
                {
                    "name": thm_name,
                    "status": status,
                    "checksum": "abc",
                }
                for thm_name, status in theorems_status
            ]
        }
        if manifest_status:
            manifest_data["status"] = manifest_status

        with open(
            os.path.join(root_dir, "proof_manifest.json"), "w", encoding="utf-8"
        ) as f:
            json.dump(manifest_data, f)

        return paper_dir

    def test_unproven_theorem_status_halts_execution(self):
        """Unproven theorem status (e.g. sorry, stub, axiom, error) halts build before generating TeX files."""
        for bad_status in [
            "sorry",
            "stub",
            "axiom",
            "error",
            "unverified",
            "unknown_status",
        ]:
            with tempfile.TemporaryDirectory() as root_dir:
                paper_dir = self._setup_environment(
                    root_dir,
                    [
                        ("verified_theorem", "proven"),
                        ("incomplete_theorem", bad_status),
                    ],
                )
                exit_code, output = self._run_ingest_script(root_dir, paper_dir)

                self.assertEqual(exit_code, 1)
                self.assertIn("Error: Theorem 'incomplete_theorem' is unproven", output)
                self.assertIn(f"status: '{bad_status}'", output)
                self.assertFalse(
                    os.path.exists(os.path.join(paper_dir, "telemetry.tex"))
                )
                self.assertFalse(
                    os.path.exists(os.path.join(paper_dir, "verification_manifest.tex"))
                )

    def test_unverified_manifest_status_halts_execution(self):
        """Manifest with top-level 'unverified' status halts build immediately."""
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = self._setup_environment(
                root_dir,
                [("some_theorem", "proven")],
                manifest_status="unverified",
            )
            exit_code, output = self._run_ingest_script(root_dir, paper_dir)

            self.assertEqual(exit_code, 1)
            self.assertIn("Proof manifest status is 'unverified'", output)
            self.assertFalse(os.path.exists(os.path.join(paper_dir, "telemetry.tex")))

    def test_deprecated_bypass_flags_halt_execution(self):
        """Passing deprecated bypass flags triggers immediate rejection."""
        for flag in [
            "ALLOW_UNVERIFIED_BUILD",
            "UALBF_SKIP_VALIDATION",
            "UALBF_DUMMY_PAPER_CI",
        ]:
            with tempfile.TemporaryDirectory() as root_dir:
                paper_dir = self._setup_environment(
                    root_dir,
                    [("some_theorem", "proven")],
                )
                exit_code, output = self._run_ingest_script(
                    root_dir, paper_dir, env_vars={flag: "1"}
                )

                self.assertEqual(exit_code, 1)
                self.assertIn("Bypass options are deprecated", output)
                self.assertFalse(
                    os.path.exists(os.path.join(paper_dir, "telemetry.tex"))
                )


class TestMakeMacroName(unittest.TestCase):
    def test_make_macro_name_formatting(self):
        self.assertEqual(ingest_cert.make_macro_name("thm_123"), "HashThmOneTwoThree")
        self.assertEqual(
            ingest_cert.make_macro_name("fermat.3_sub"), "HashFermatThreeSub"
        )
        self.assertEqual(ingest_cert.make_macro_name("pure_spec"), "HashPureSpec")
        self.assertEqual(
            ingest_cert.make_macro_name("0123456789"),
            "HashZeroOneTwoThreeFourFiveSixSevenEightNine",
        )


class TestLoadBounds(unittest.TestCase):
    def test_load_bounds_missing_file_raises_ingest_error(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            missing_path = os.path.join(tmp_dir, "no_bounds.json")
            with self.assertRaises(ingest_cert.IngestError) as cm:
                ingest_cert.load_bounds(missing_path)
            self.assertIn("not found", str(cm.exception))

    def test_load_bounds_missing_required_key_raises_ingest_error(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            bounds_path = os.path.join(tmp_dir, "bad_bounds.json")
            with open(bounds_path, "w", encoding="utf-8") as f:
                json.dump({"omega_bounds": {}}, f)
            with self.assertRaises(ingest_cert.IngestError) as cm:
                ingest_cert.load_bounds(bounds_path)
            self.assertIn("missing required key", str(cm.exception))

    def test_load_bounds_success(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            bounds_path = os.path.join(tmp_dir, "bounds.json")
            valid_data = {
                "omega_bounds": {},
                "euler_ceiling": _minimal_euler_ceiling(),
                "search_bounds": {},
            }
            with open(bounds_path, "w", encoding="utf-8") as f:
                json.dump(valid_data, f)
            res = ingest_cert.load_bounds(bounds_path)
            self.assertEqual(res["euler_ceiling"]["num"], 20067)
            self.assertEqual(res["euler_ceiling"]["div_3"]["num"], 20092)


class TestTelemetryMathAndHalts(unittest.TestCase):
    def _create_env(self, root_dir, cert_extra=None, manifest_data=None):
        paper_dir = os.path.join(root_dir, "paper")
        os.makedirs(paper_dir, exist_ok=True)

        bounds_data = {
            "omega_bounds": {
                "prasad_sunitha": {"proof_bound": 15, "engine_justified_gap": 0},
                "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
            },
            "euler_ceiling": _minimal_euler_ceiling(),
            "search_bounds": {
                "target_min_log10": {"value": 35},
                "target_max_log10": {"value": 37},
            },
        }
        bounds_bytes = json.dumps(bounds_data).encode("utf-8")
        bounds_hash = hashlib.sha256(bounds_bytes).hexdigest()

        bounds_path = os.path.join(root_dir, "bounds_manifest.json")
        with open(bounds_path, "wb") as f:
            f.write(bounds_bytes)

        if manifest_data is None:
            manifest_data = {
                "status": "verified",
                "bounds_manifest_hash": bounds_hash,
                "theorems": [
                    {"name": "thm_one", "status": "proven", "checksum": "abc1"}
                ],
            }
        else:
            manifest_data["bounds_manifest_hash"] = bounds_hash

        manifest_bytes = json.dumps(manifest_data).encode("utf-8")
        manifest_hash = hashlib.sha256(manifest_bytes).hexdigest()

        manifest_path = os.path.join(root_dir, "proof_manifest.json")
        with open(manifest_path, "wb") as f:
            f.write(manifest_bytes)

        cert = _minimal_cert(manifest_hash=manifest_hash, extra_telemetry=cert_extra)
        cert_path = os.path.join(paper_dir, "cert.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)

        return paper_dir, bounds_path, manifest_path, cert_path

    def test_missing_required_telemetry_field_halts(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)
            bounds_path = os.path.join(root_dir, "bounds_manifest.json")
            with open(bounds_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "omega_bounds": {
                            "prasad_sunitha": {
                                "proof_bound": 15,
                                "engine_justified_gap": 0,
                            },
                            "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
                        },
                        "euler_ceiling": _minimal_euler_ceiling(),
                        "search_bounds": {},
                    },
                    f,
                )

            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump({"status": "verified", "theorems": []}, f)

            mbytes = cert_util.BoundedJSONLoader().read_file_bytes(manifest_path)
            mhash = hash_util.hash_bytes(mbytes)

            cert = _minimal_cert(manifest_hash=mhash)
            del cert["telemetry"]["phase2_execution_time_ms"]
            cert_path = os.path.join(paper_dir, "cert.json")
            with open(cert_path, "w", encoding="utf-8") as f:
                json.dump(cert, f)

            with self.assertRaises(ingest_cert.IngestError) as cm:
                ingest_cert.write_telemetry_tex(
                    cert_path=cert_path,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=paper_dir,
                )
            self.assertIn("phase2_execution_time_ms", str(cm.exception))

    def test_bounds_exceeded_halts(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir, bounds_path, manifest_path, cert_path = self._create_env(
                root_dir, cert_extra={"bounds_exceeded": True}
            )
            with self.assertRaises(ingest_cert.IngestError) as cm:
                ingest_cert.write_telemetry_tex(
                    cert_path=cert_path,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=paper_dir,
                )
            self.assertIn("bounds_exceeded", str(cm.exception))

    def test_math_interruptions_halts(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir, bounds_path, manifest_path, cert_path = self._create_env(
                root_dir, cert_extra={"math_interruptions": 3}
            )
            with self.assertRaises(ingest_cert.IngestError) as cm:
                ingest_cert.write_telemetry_tex(
                    cert_path=cert_path,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=paper_dir,
                )
            self.assertIn("math_interruptions", str(cm.exception))

    def test_telemetry_math_successful_write(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir, bounds_path, manifest_path, cert_path = self._create_env(
                root_dir,
                cert_extra={
                    "abundance_pruned": 800,
                    "raycast_pruned": 200,
                    "phase2_execution_time_ms": 2000,
                },
            )
            ingest_cert.write_telemetry_tex(
                cert_path=cert_path,
                manifest_path=manifest_path,
                bounds_path=bounds_path,
                output_dir=paper_dir,
            )
            with open(os.path.join(paper_dir, "telemetry.tex"), encoding="utf-8") as f:
                tex_content = f.read()
            self.assertIn("\\newcommand{\\TelemetryPhaseTwoTime}{2.00}", tex_content)
            self.assertIn("\\newcommand{\\TelemetryPruned}{1,000}", tex_content)
            self.assertIn("\\newcommand{\\TelemetryAbundancePct}{80.0}", tex_content)
            self.assertIn("\\newcommand{\\TelemetryRaycastPct}{20.0}", tex_content)


class TestChainOfTrust(unittest.TestCase):
    def test_manifest_hash_mismatch_halts(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)

            bounds_path = os.path.join(root_dir, "bounds_manifest.json")
            with open(bounds_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "omega_bounds": {
                            "prasad_sunitha": {
                                "proof_bound": 15,
                                "engine_justified_gap": 0,
                            },
                            "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
                        },
                        "euler_ceiling": _minimal_euler_ceiling(),
                        "search_bounds": {},
                    },
                    f,
                )

            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump({"status": "verified", "theorems": []}, f)

            cert = _minimal_cert(
                manifest_hash="0000000000000000000000000000000000000000000000000000000000000000"
            )
            cert_path = os.path.join(paper_dir, "cert.json")
            with open(cert_path, "w", encoding="utf-8") as f:
                json.dump(cert, f)

            with self.assertRaises(ingest_cert.IngestError):
                ingest_cert.write_telemetry_tex(
                    cert_path=cert_path,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=paper_dir,
                )


class TestCheckManuscriptCompliance(unittest.TestCase):
    def test_manual_macro_definition_detected(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            telemetry_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(telemetry_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryPhaseTwoTime}{2.00}\n")

            bad_tex = os.path.join(tmp_dir, "bad_section.tex")
            with open(bad_tex, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\ClaimedPhaseTwoTime}{2.00}\n")

            with self.assertRaises(ingest_cert.IngestError) as cm:
                ingest_cert.check_manuscript_compliance(
                    base_dir=tmp_dir, telemetry_tex_path=telemetry_path
                )
            self.assertIn("Manual definition of verification macros", str(cm.exception))

    def test_commented_violations_ignored(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            telemetry_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(telemetry_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryPhaseTwoTime}{2.00}\n")

            commented_tex = os.path.join(tmp_dir, "commented_section.tex")
            with open(commented_tex, "w", encoding="utf-8") as f:
                f.write("% \\newcommand{\\ClaimedPhaseTwoTime}{2.00}\n")
                f.write("% Hardcoded bound 10^{40}\n")
                f.write("Valid prose text with \\TelemetryMaxLog.\n")

            ok = ingest_cert.check_manuscript_compliance(
                base_dir=tmp_dir,
                telemetry_tex_path=telemetry_path,
                raise_on_error=False,
            )
            self.assertTrue(ok)

    def test_hardcoded_exponent_bound_detected(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            telemetry_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(telemetry_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryMaxLog}{43}\n")

            bad_tex = os.path.join(tmp_dir, "bad_bound.tex")
            with open(bad_tex, "w", encoding="utf-8") as f:
                f.write("Pushed the lower bound to $10^{43}$.\n")

            ok = ingest_cert.check_manuscript_compliance(
                base_dir=tmp_dir,
                telemetry_tex_path=telemetry_path,
                raise_on_error=False,
            )
            self.assertFalse(ok)

    def test_telemetry_macro_on_same_line_does_not_bypass_hardcoded_metric(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            telemetry_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(telemetry_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryMaxLog}{43}\n")
                f.write("\\newcommand{\\TelemetryPhaseTwoTime}{2.00}\n")

            bad_tex = os.path.join(tmp_dir, "bypass_attempt.tex")
            with open(bad_tex, "w", encoding="utf-8") as f:
                f.write("The bound is $10^{43}$ (see \\TelemetryMaxLog).\n")
                f.write("Runtime was 2.00s (see \\TelemetryPhaseTwoTime).\n")

            ok = ingest_cert.check_manuscript_compliance(
                base_dir=tmp_dir,
                telemetry_tex_path=telemetry_path,
                raise_on_error=False,
            )
            self.assertFalse(ok)

    def test_dynamic_bounds_from_bounds_manifest(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            bounds_path = os.path.join(tmp_dir, "bounds_manifest.json")
            bounds_data = {
                "omega_bounds": {},
                "euler_ceiling": _minimal_euler_ceiling(),
                "search_bounds": {
                    "target_max_log10": {"value": 50},
                    "target_min_log10": {"value": 30},
                },
            }
            with open(bounds_path, "w", encoding="utf-8") as f:
                json.dump(bounds_data, f)

            telemetry_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(telemetry_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryMaxLog}{50}\n")

            bad_tex = os.path.join(tmp_dir, "custom_bound.tex")
            with open(bad_tex, "w", encoding="utf-8") as f:
                f.write("Pushed bound to $10^{50}$.\n")

            ok = ingest_cert.check_manuscript_compliance(
                base_dir=tmp_dir,
                telemetry_tex_path=telemetry_path,
                bounds_path=bounds_path,
                raise_on_error=False,
            )
            self.assertFalse(ok)

    def test_missing_bounds_manifest_fallback_to_telemetry_tex(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            nonexistent_bounds = os.path.join(tmp_dir, "nonexistent.json")
            telemetry_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(telemetry_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryMaxLog}{43}\n")

            bad_tex = os.path.join(tmp_dir, "fallback_bound.tex")
            with open(bad_tex, "w", encoding="utf-8") as f:
                f.write("Pushed bound to $10^{43}$.\n")

            ok = ingest_cert.check_manuscript_compliance(
                base_dir=tmp_dir,
                telemetry_tex_path=telemetry_path,
                bounds_path=nonexistent_bounds,
                raise_on_error=False,
            )
            self.assertFalse(ok)

    def test_def_redefinition_detected(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            telemetry_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(telemetry_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryMaxLog}{43}\n")

            bad_tex = os.path.join(tmp_dir, "def_redef.tex")
            with open(bad_tex, "w", encoding="utf-8") as f:
                f.write("\\def\\TelemetryMaxLog{43}\n")

            ok = ingest_cert.check_manuscript_compliance(
                base_dir=tmp_dir,
                telemetry_tex_path=telemetry_path,
                raise_on_error=False,
            )
            self.assertFalse(ok)

    def test_valid_macro_usage_passes(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            telemetry_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(telemetry_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryMaxLog}{43}\n")

            good_tex = os.path.join(tmp_dir, "good_section.tex")
            with open(good_tex, "w", encoding="utf-8") as f:
                f.write("Pushed lower bound to $10^{\\TelemetryMaxLog}$.\n")

            ok = ingest_cert.check_manuscript_compliance(
                base_dir=tmp_dir,
                telemetry_tex_path=telemetry_path,
                raise_on_error=False,
            )
            self.assertTrue(ok)


class TestIngestCertFileSizeLimit(unittest.TestCase):
    def test_oversized_bounds_manifest_raises_error(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            bounds_path = os.path.join(tmp_dir, "large_bounds.json")
            with open(bounds_path, "wb") as f:
                f.write(b"x" * (11 * 1024 * 1024))

            with self.assertRaises(ingest_cert.IngestError):
                ingest_cert.load_bounds(bounds_path=bounds_path)

    def test_oversized_proof_manifest_raises_error(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            manifest_path = os.path.join(tmp_dir, "large_manifest.json")
            with open(manifest_path, "wb") as f:
                f.write(b"x" * (11 * 1024 * 1024))

            with self.assertRaises(ingest_cert.IngestError):
                ingest_cert.check_manifest(manifest_path=manifest_path)


class TestCertPathFallback(unittest.TestCase):
    def test_formal_certificate_fallback_resolution(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)

            bounds_data = {
                "omega_bounds": {
                    "prasad_sunitha": {"proof_bound": 15, "engine_justified_gap": 0},
                    "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
                },
                "euler_ceiling": _minimal_euler_ceiling(),
                "search_bounds": {
                    "target_min_log10": {"value": 35},
                    "target_max_log10": {"value": 37},
                },
            }
            bounds_bytes = json.dumps(bounds_data).encode("utf-8")
            bounds_hash = hashlib.sha256(bounds_bytes).hexdigest()

            bounds_path = os.path.join(root_dir, "bounds_manifest.json")
            with open(bounds_path, "wb") as f:
                f.write(bounds_bytes)

            manifest_data = {
                "status": "verified",
                "bounds_manifest_hash": bounds_hash,
                "theorems": [
                    {"name": "thm_one", "status": "proven", "checksum": "abc1"}
                ],
            }
            manifest_bytes = json.dumps(manifest_data).encode("utf-8")
            manifest_hash = hashlib.sha256(manifest_bytes).hexdigest()

            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            with open(manifest_path, "wb") as f:
                f.write(manifest_bytes)

            cert = _minimal_cert(
                manifest_hash=manifest_hash,
                extra_telemetry={
                    "phase1_execution_time_ms": 100,
                    "phase2_execution_time_ms": 2000,
                    "total_branches_searched": 1000,
                    "abundance_pruned": 800,
                    "raycast_pruned": 200,
                },
            )

            cert_path = os.path.join(paper_dir, "formal_certificate.json")
            with open(cert_path, "w", encoding="utf-8") as f:
                json.dump(cert, f)

            orig_env = os.environ.get("UALBF_CERT_PATH")
            try:
                os.environ.pop("UALBF_CERT_PATH", None)
                ingest_cert.write_telemetry_tex(
                    cert_path=None,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=paper_dir,
                )
                self.assertTrue(
                    os.path.exists(os.path.join(paper_dir, "telemetry.tex"))
                )
            finally:
                if orig_env is not None:
                    os.environ["UALBF_CERT_PATH"] = orig_env
                else:
                    os.environ.pop("UALBF_CERT_PATH", None)


class TestMissingVerificationLib(unittest.TestCase):
    def test_ingest_cert_aborts_without_verification_lib(self):
        with (
            mock.patch.object(cert_util, "_has_verification_lib", False),
            self.assertRaises(ImportError) as cm,
        ):
            ingest_cert.check_manifest("dummy_path")
        self.assertIn("make -C ualbf-project verification-lib", str(cm.exception))

    def test_ingest_cert_main_exits_one_without_verification_lib(self):
        captured_err = io.StringIO()
        with (
            mock.patch.object(cert_util, "_has_verification_lib", False),
            mock.patch.object(sys, "stderr", captured_err),
            self.assertRaises(SystemExit) as cm,
        ):
            ingest_cert.main(manifest_path="dummy_path")
        self.assertEqual(cm.exception.code, 1)
        self.assertIn("make -C ualbf-project verification-lib", captured_err.getvalue())


class TestIngestCertCLI(unittest.TestCase):
    """CLI tests for argparse flags, help, unknown flags, and malformed inputs."""

    def _run_cli(self, args, cwd, env_overrides=None):
        script_path = os.path.join(paper_dir, "ingest_cert.py")
        env = os.environ.copy()
        if env_overrides:
            env.update(env_overrides)
        return subprocess.run(
            [sys.executable, script_path, *args],
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_help_and_short_help_exit_zero_with_no_writes(self):
        for flag in ("--help", "-h"):
            with tempfile.TemporaryDirectory() as tmp_dir:
                proc = self._run_cli([flag], cwd=tmp_dir)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertIn("usage:", proc.stdout.lower())
                self.assertIn("--cert", proc.stdout)
                self.assertIn("--manifest", proc.stdout)
                self.assertIn("--bounds", proc.stdout)
                self.assertIn("--output-dir", proc.stdout)
                self.assertEqual(os.listdir(tmp_dir), [])

    def test_unknown_flag_exits_two(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            proc = self._run_cli(["--bogus"], cwd=tmp_dir)
            self.assertEqual(proc.returncode, 2)
            self.assertIn("unrecognized arguments", proc.stderr.lower())
            self.assertEqual(os.listdir(tmp_dir), [])

    def test_cli_flags_override_paths_and_succeed(self):
        with tempfile.TemporaryDirectory() as root_dir:
            helper = TestTelemetryMathAndHalts()
            out_dir, bounds_path, manifest_path, cert_path = helper._create_env(
                root_dir
            )
            with tempfile.TemporaryDirectory() as run_cwd:
                proc = self._run_cli(
                    [
                        "--cert",
                        cert_path,
                        "--manifest",
                        manifest_path,
                        "--bounds",
                        bounds_path,
                        "--output-dir",
                        out_dir,
                    ],
                    cwd=run_cwd,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertTrue(os.path.exists(os.path.join(out_dir, "telemetry.tex")))
                self.assertTrue(
                    os.path.exists(os.path.join(out_dir, "verification_manifest.tex"))
                )
                self.assertEqual(os.listdir(run_cwd), [])

    def test_malformed_json_cert_exits_one_stderr_no_traceback(self):
        with tempfile.TemporaryDirectory() as root_dir:
            helper = TestTelemetryMathAndHalts()
            out_dir, bounds_path, manifest_path, cert_path = helper._create_env(
                root_dir
            )
            with open(cert_path, "w", encoding="utf-8") as f:
                f.write("{not valid json")
            proc = self._run_cli(
                [
                    "--cert",
                    cert_path,
                    "--manifest",
                    manifest_path,
                    "--bounds",
                    bounds_path,
                    "--output-dir",
                    out_dir,
                ],
                cwd=root_dir,
                env_overrides={"UALBF_TRUSTED_PUBLIC_KEY": ""},
            )
            self.assertEqual(proc.returncode, 1)
            self.assertTrue(proc.stderr.strip())
            self.assertNotIn("Traceback", proc.stderr)

    def test_deprecated_env_var_exits_one_stderr_no_traceback(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            proc = self._run_cli(
                [],
                cwd=tmp_dir,
                env_overrides={"UALBF_SKIP_VALIDATION": "1"},
            )
            self.assertEqual(proc.returncode, 1)
            self.assertIn("Bypass options are deprecated", proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)


class TestAtomicTelemetryWrite(unittest.TestCase):
    """Verify telemetry.tex and verification_manifest.tex are never truncated on failure."""

    SENTINEL_TELEMETRY = "% SENTINEL telemetry.tex content\n\\newcommand{\\TelemetryCommitHash}{sentinel123}\n"
    SENTINEL_VERIF = "% SENTINEL verification_manifest.tex content\n"

    def _prepare_with_sentinels(self, root_dir, cert_extra=None, manifest_data=None):
        helper = TestTelemetryMathAndHalts()
        out_dir, bounds_path, manifest_path, cert_path = helper._create_env(
            root_dir, cert_extra=cert_extra, manifest_data=manifest_data
        )
        telemetry_path = os.path.join(out_dir, "telemetry.tex")
        verif_path = os.path.join(out_dir, "verification_manifest.tex")
        with open(telemetry_path, "w", encoding="utf-8") as f:
            f.write(self.SENTINEL_TELEMETRY)
        with open(verif_path, "w", encoding="utf-8") as f:
            f.write(self.SENTINEL_VERIF)
        return (
            out_dir,
            bounds_path,
            manifest_path,
            cert_path,
            telemetry_path,
            verif_path,
        )

    def _assert_sentinels_intact(self, telemetry_path, verif_path, out_dir):
        with open(telemetry_path, encoding="utf-8") as f:
            self.assertEqual(f.read(), self.SENTINEL_TELEMETRY)
        with open(verif_path, encoding="utf-8") as f:
            self.assertEqual(f.read(), self.SENTINEL_VERIF)
        leftover_tmps = [p for p in os.listdir(out_dir) if p.endswith(".tmp")]
        self.assertEqual(leftover_tmps, [])

    def test_atomic_non_truncation_on_validation_failures(self):
        scenarios = [
            "bad_signature",
            "malformed_json",
            "commit_mismatch",
            "future_timestamp",
            "missing_key",
            "bounds_exceeded",
            "math_interruptions",
            "manifest_hash_mismatch",
        ]
        for scenario in scenarios:
            with (
                self.subTest(scenario=scenario),
                tempfile.TemporaryDirectory() as root_dir,
            ):
                cert_extra: dict[str, object] | None = None
                if scenario == "bounds_exceeded":
                    cert_extra = {"bounds_exceeded": True}
                elif scenario == "math_interruptions":
                    cert_extra = {"math_interruptions": 2}

                (
                    out_dir,
                    bounds_path,
                    manifest_path,
                    cert_path,
                    telemetry_path,
                    verif_path,
                ) = self._prepare_with_sentinels(root_dir, cert_extra=cert_extra)

                if scenario == "bad_signature":
                    with open(cert_path, encoding="utf-8") as f:
                        cert = json.load(f)
                    cert["signature"] = "00" * 64
                    with open(cert_path, "w", encoding="utf-8") as f:
                        json.dump(cert, f)
                elif scenario == "malformed_json":
                    with open(cert_path, "w", encoding="utf-8") as f:
                        f.write("{broken json")
                elif scenario == "commit_mismatch":
                    with open(cert_path, encoding="utf-8") as f:
                        cert = json.load(f)
                    cert["commit_hash"] = "deadbeef" * 5
                    with open(cert_path, "w", encoding="utf-8") as f:
                        json.dump(cert, f)
                elif scenario == "future_timestamp":
                    with open(cert_path, encoding="utf-8") as f:
                        cert = json.load(f)
                    cert["timestamp"] = time.time() + 3600
                    with open(cert_path, "w", encoding="utf-8") as f:
                        json.dump(cert, f)
                elif scenario == "missing_key":
                    with open(cert_path, encoding="utf-8") as f:
                        cert = json.load(f)
                    del cert["telemetry"]["phase2_execution_time_ms"]
                    with open(cert_path, "w", encoding="utf-8") as f:
                        json.dump(cert, f)
                elif scenario == "manifest_hash_mismatch":
                    cert = _minimal_cert(manifest_hash="0" * 64)
                    with open(cert_path, "w", encoding="utf-8") as f:
                        json.dump(cert, f)

                with self.assertRaises(ingest_cert.IngestError) as cm:
                    ingest_cert.write_telemetry_tex(
                        cert_path=cert_path,
                        manifest_path=manifest_path,
                        bounds_path=bounds_path,
                        output_dir=out_dir,
                    )
                self.assertTrue(str(cm.exception).strip())
                self._assert_sentinels_intact(telemetry_path, verif_path, out_dir)

    def test_atomic_write_cleans_up_temp_file_on_replace_error(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            target = os.path.join(tmp_dir, "telemetry.tex")
            with open(target, "w", encoding="utf-8") as f:
                f.write(self.SENTINEL_TELEMETRY)

            with (
                mock.patch("os.replace", side_effect=OSError("disk full")),
                self.assertRaises(OSError),
            ):
                ingest_cert._atomic_write_text(target, "new content")

            with open(target, encoding="utf-8") as f:
                self.assertEqual(f.read(), self.SENTINEL_TELEMETRY)
            leftover_tmps = [p for p in os.listdir(tmp_dir) if p.endswith(".tmp")]
            self.assertEqual(leftover_tmps, [])


class TestManifestMacrosAndGuardrails(unittest.TestCase):
    """Tests for manifest-derived sieve/Lean macros, module summary table, and compliance guardrails."""

    def _create_manifest_env(self, root_dir, sieve_limit=0, max_exponent=0):
        out_dir = os.path.join(root_dir, "paper")
        os.makedirs(out_dir, exist_ok=True)

        bounds_data = {
            "omega_bounds": {
                "prasad_sunitha": {"proof_bound": 15, "engine_justified_gap": 0},
                "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
            },
            "euler_ceiling": _minimal_euler_ceiling(),
            "search_bounds": {
                "target_min_log10": {"value": 37},
                "target_max_log10": {"value": 43},
                "sieve_limit": {"value": sieve_limit},
                "max_exponent": {"value": max_exponent},
                "prefix_stop_threshold": {"value": 100000000000},
            },
        }
        bounds_bytes = json.dumps(bounds_data).encode("utf-8")
        bounds_hash = hashlib.sha256(bounds_bytes).hexdigest()
        bounds_path = os.path.join(root_dir, "bounds_manifest.json")
        with open(bounds_path, "wb") as f:
            f.write(bounds_bytes)

        manifest_data = {
            "status": "verified",
            "bounds_manifest_hash": bounds_hash,
            "theorems": [
                {
                    "name": "UALBF.QPN.Valuation.exact_val",
                    "file": "UALBF/QPN/Valuation.lean",
                    "status": "proven",
                    "checksum": "aaa1",
                },
                {
                    "name": "UALBF.QPN.TouchardQPN.touchard_mod24",
                    "file": "UALBF/QPN/TouchardQPN.lean",
                    "status": "proven",
                    "checksum": "bbb2",
                },
                {
                    "name": "UALBF.QPN.ABCBridge.qpn_abc_radical_sigma_lower_bound",
                    "file": "UALBF/QPN/ABCBridge.lean",
                    "status": "conjectural",
                    "hypothesis_dependency": "ABCConjectureStatement",
                    "checksum": "ccc3",
                },
            ],
        }
        manifest_bytes = json.dumps(manifest_data).encode("utf-8")
        manifest_hash = hashlib.sha256(manifest_bytes).hexdigest()
        manifest_path = os.path.join(root_dir, "proof_manifest.json")
        with open(manifest_path, "wb") as f:
            f.write(manifest_bytes)

        cert = _minimal_cert(manifest_hash=manifest_hash)
        cert_path = os.path.join(out_dir, "cert.json")
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f)

        return out_dir, bounds_path, manifest_path, cert_path

    def test_emits_manifest_sieve_and_lean_macros_and_module_table(self):
        with tempfile.TemporaryDirectory() as root_dir:
            out_dir, bounds_path, manifest_path, cert_path = self._create_manifest_env(
                root_dir, sieve_limit=0, max_exponent=0
            )
            ingest_cert.write_telemetry_tex(
                cert_path=cert_path,
                manifest_path=manifest_path,
                bounds_path=bounds_path,
                output_dir=out_dir,
            )

            with open(os.path.join(out_dir, "telemetry.tex"), encoding="utf-8") as f:
                tel_tex = f.read()
            self.assertIn(
                "\\newcommand{\\ManifestPrefixStopThreshold}{100,000,000,000}",
                tel_tex,
            )
            self.assertIn(
                "\\newcommand{\\ManifestEffectiveSieveLimit}{316,227}",
                tel_tex,
            )
            self.assertIn(
                "\\newcommand{\\ManifestSieveLimitMode}{dynamic}",
                tel_tex,
            )
            self.assertIn(
                "\\newcommand{\\ManifestProvenTheoremCount}{2}",
                tel_tex,
            )
            self.assertIn(
                "\\newcommand{\\ManifestConjecturalTheoremCount}{1}",
                tel_tex,
            )
            self.assertIn(
                "\\newcommand{\\ManifestModuleCount}{3}",
                tel_tex,
            )

            with open(
                os.path.join(out_dir, "verification_manifest.tex"), encoding="utf-8"
            ) as f:
                verif_tex = f.read()
            self.assertIn(
                "\\begin{longtable}{|>{\\raggedright\\arraybackslash}p{\\dimexpr0.66\\textwidth-2\\tabcolsep-1.5\\arrayrulewidth\\relax}|>{\\raggedleft\\arraybackslash}p{\\dimexpr0.14\\textwidth-2\\tabcolsep-1.25\\arrayrulewidth\\relax}|>{\\raggedleft\\arraybackslash}p{\\dimexpr0.20\\textwidth-2\\tabcolsep-1.25\\arrayrulewidth\\relax}|}",
                verif_tex,
            )
            self.assertIn("\\label{tab:module_manifest}", verif_tex)
            self.assertNotIn("\\begin{table}[htbp]", verif_tex)
            self.assertIn("\\texttt{UALBF/QPN/Valuation.lean} & 1 & 0", verif_tex)
            self.assertIn("\\texttt{UALBF/QPN/TouchardQPN.lean} & 1 & 0", verif_tex)
            self.assertIn("\\texttt{UALBF/QPN/ABCBridge.lean} & 0 & 1", verif_tex)
            self.assertIn(
                "\\textbf{Total (3 modules)} & \\textbf{2} & \\textbf{1}", verif_tex
            )

    def test_long_theorem_and_module_names_insert_allowbreak(self):
        long_thm = (
            "UALBF.Pure.RationalBounds."
            "instVerifyHeadProductOfFactLtRatProdNatFilterPrimeIccOfNatHDivHPowCastHSubEULER_CEILING_DEN"
        )
        formatted_thm = ingest_cert._format_theorem_name_latex(long_thm)
        self.assertIn("inst\\allowbreak{}Verify\\allowbreak{}Head", formatted_thm)
        self.assertIn("\\_\\allowbreak{}CEILING\\_\\allowbreak{}DEN", formatted_thm)
        for seg in formatted_thm.replace("\\_", "_").split("\\allowbreak{}"):
            self.assertLessEqual(len(seg), ingest_cert._LATEX_UNBREAKABLE_SEGMENT_LIMIT)

        long_all_lower = "a" * 60
        formatted_lower = ingest_cert._format_theorem_name_latex(long_all_lower)
        self.assertIn("\\allowbreak{}", formatted_lower)
        for seg in formatted_lower.split("\\allowbreak{}"):
            self.assertLessEqual(len(seg), ingest_cert._LATEX_UNBREAKABLE_SEGMENT_LIMIT)

        long_mod = "QuasiperfectCerts/SigmaSmoothness139CertAssembly.lean"
        formatted_mod = ingest_cert._format_module_path_latex(long_mod)
        self.assertIn("QuasiperfectCerts/\\allowbreak{}", formatted_mod)
        for seg in formatted_mod.split("\\allowbreak{}"):
            self.assertLessEqual(len(seg), ingest_cert._LATEX_UNBREAKABLE_SEGMENT_LIMIT)

    def test_removed_architecture_terms_rejected(self):
        for bad_line in [
            "The engine uses \\texttt{Rns512} arithmetic.\n",
            "Legacy RNS512 channels were used.\n",
            "GPU batching via Apple Metal shaders.\n",
            "Uses Montgomery multiplication on 512-bit words.\n",
            "Hot-path predicate \\texttt{check\\_\\allowbreak{}cdg\\_\\allowbreak{}forced\\_\\allowbreak{}kill} runs in Rust.\n",
            "Cross-checked against \\texttt{ualbf\\_\\allowbreak{}check\\_\\allowbreak{}cdg\\_\\allowbreak{}forced\\_\\allowbreak{}kill}.\n",
            "Its CDG forced-cascade rule prunes branches.\n",
            "The CDG ``forced cascade'' treats primes as forced.\n",
            "Emits \\texttt{cdg\\_forced\\_cascade} traces.\n",
        ]:
            with (
                self.subTest(bad_line=bad_line.strip()),
                tempfile.TemporaryDirectory() as tmp_dir,
            ):
                tel_path = os.path.join(tmp_dir, "telemetry.tex")
                with open(tel_path, "w", encoding="utf-8") as f:
                    f.write("\\newcommand{\\TelemetryMaxLog}{43}\n")
                sec_path = os.path.join(tmp_dir, "section.tex")
                with open(sec_path, "w", encoding="utf-8") as f:
                    f.write(bad_line)

                captured_err = io.StringIO()
                with mock.patch.object(sys, "stderr", captured_err):
                    ok = ingest_cert.check_manuscript_compliance(
                        base_dir=tmp_dir,
                        telemetry_tex_path=tel_path,
                        raise_on_error=False,
                    )
                self.assertFalse(ok)
                self.assertIn("Removed architecture term", captured_err.getvalue())

    def test_historical_citation_opt_out_allows_legitimate_citations(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            tel_path = os.path.join(tmp_dir, "telemetry.tex")
            with open(tel_path, "w", encoding="utf-8") as f:
                f.write("\\newcommand{\\TelemetryMaxLog}{43}\n")
            sec_path = os.path.join(tmp_dir, "section.tex")
            with open(sec_path, "w", encoding="utf-8") as f:
                f.write(
                    "See Montgomery (1973) on pair correlation. % allow-historical-citation\n"
                    "The legacy CDG forced-cascade rule was removed in #566. % allow-historical-citation\n"
                    "\\begin{historicalnote}\n"
                    "Earlier prototypes considered Apple Metal, Rns512, and check\\_cdg\\_forced\\_kill.\n"
                    "\\end{historicalnote}\n"
                )
            ok = ingest_cert.check_manuscript_compliance(
                base_dir=tmp_dir,
                telemetry_tex_path=tel_path,
                raise_on_error=False,
            )
            self.assertTrue(ok)

    def test_legacy_sieve_bounds_rejected_in_dynamic_mode(self):
        for bad_line in [
            "Primes below 250{,}000 are sieved.\n",
            "Primes below 250,000 are sieved.\n",
            "Exponents satisfy $2e \\le 8$.\n",
            "Exponents $2e \\in \\{2, 4, 6, 8\\}$ are tested.\n",
        ]:
            with (
                self.subTest(bad_line=bad_line.strip()),
                tempfile.TemporaryDirectory() as tmp_dir,
            ):
                bounds_path = os.path.join(tmp_dir, "bounds_manifest.json")
                with open(bounds_path, "w", encoding="utf-8") as f:
                    json.dump(
                        {
                            "search_bounds": {
                                "sieve_limit": {"value": 0},
                                "max_exponent": {"value": 0},
                                "prefix_stop_threshold": {"value": 100000000000},
                            }
                        },
                        f,
                    )
                tel_path = os.path.join(tmp_dir, "telemetry.tex")
                with open(tel_path, "w", encoding="utf-8") as f:
                    f.write("\\newcommand{\\TelemetryMaxLog}{43}\n")
                sec_path = os.path.join(tmp_dir, "section.tex")
                with open(sec_path, "w", encoding="utf-8") as f:
                    f.write(bad_line)

                captured_err = io.StringIO()
                with mock.patch.object(sys, "stderr", captured_err):
                    ok = ingest_cert.check_manuscript_compliance(
                        base_dir=tmp_dir,
                        telemetry_tex_path=tel_path,
                        bounds_path=bounds_path,
                        raise_on_error=False,
                    )
                self.assertFalse(ok)
                self.assertIn("Hardcoded legacy sieve bound", captured_err.getvalue())

    def test_unknown_lean_theorem_name_rejected_by_validate_paper(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            p_dir = os.path.join(tmp_dir, "paper")
            os.makedirs(p_dir, exist_ok=True)
            manifest_path = os.path.join(tmp_dir, "proof_manifest.json")
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "theorems": [
                            {
                                "name": "UALBF.QPN.AbundancyBound.abundancy_starvation",
                                "status": "proven",
                                "checksum": "abc",
                            }
                        ]
                    },
                    f,
                )
            with open(os.path.join(p_dir, "main.tex"), "w", encoding="utf-8") as f:
                f.write(
                    "Valid: \\texttt{UALBF.QPN.AbundancyBound.abundancy\\_starvation}.\n"
                    "Invalid: \\texttt{UALBF.QPN.Fake.nonexistent\\_theorem}.\n"
                )

            captured_err = io.StringIO()
            with mock.patch.object(sys, "stderr", captured_err):
                ok = validate_paper.validate_paper_sources(p_dir, tmp_dir)
            self.assertFalse(ok)
            self.assertIn("Unknown Lean 4 theorem reference", captured_err.getvalue())
            self.assertIn("UALBF.QPN.Fake.nonexistent_theorem", captured_err.getvalue())


class TestPublicationModeAndLayout(unittest.TestCase):
    """Tests for --publication-mode, synthetic cert rejection, bound display, and longtable wrapping."""

    def _create_publication_env(self, root_dir, highest_verified_log10=None):
        out_dir = os.path.join(root_dir, "paper")
        os.makedirs(out_dir, exist_ok=True)

        bounds_data = {
            "omega_bounds": {
                "prasad_sunitha": {"proof_bound": 15, "engine_justified_gap": 0},
                "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
            },
            "euler_ceiling": _minimal_euler_ceiling(),
            "search_bounds": {
                "target_min_log10": {"value": 37},
                "target_max_log10": {"value": 43},
                "sieve_limit": {"value": 0},
                "max_exponent": {"value": 0},
                "prefix_stop_threshold": {"value": 100000000000},
            },
            "verified_bounds": {
                "highest_verified_log10": highest_verified_log10,
                "milestones": [
                    {"target_log10": 35, "status": "pending"},
                    {"target_log10": 45, "status": "pending"},
                ],
            },
        }
        bounds_bytes = json.dumps(bounds_data).encode("utf-8")
        bounds_hash = hashlib.sha256(bounds_bytes).hexdigest()
        bounds_path = os.path.join(root_dir, "bounds_manifest.json")
        with open(bounds_path, "wb") as f:
            f.write(bounds_bytes)

        sha64 = "a" * 32 + "b" * 32
        manifest_data = {
            "status": "verified",
            "bounds_manifest_hash": bounds_hash,
            "theorems": [
                {
                    "name": "UALBF.Certificate.Soundness.checkShardedCert_sound",
                    "file": "UALBF/Certificate/Soundness.lean",
                    "status": "proven",
                    "checksum": sha64,
                },
            ],
        }
        manifest_bytes = json.dumps(manifest_data).encode("utf-8")
        manifest_hash = hashlib.sha256(manifest_bytes).hexdigest()
        manifest_path = os.path.join(root_dir, "proof_manifest.json")
        with open(manifest_path, "wb") as f:
            f.write(manifest_bytes)

        return out_dir, bounds_path, manifest_path, manifest_hash, sha64

    def test_publication_mode_manifest_only_omits_synthetic_telemetry(self):
        with tempfile.TemporaryDirectory() as root_dir:
            out_dir, bounds_path, manifest_path, _, sha64 = (
                self._create_publication_env(root_dir, highest_verified_log10=None)
            )
            orig_cert_env = os.environ.pop("UALBF_CERT_PATH", None)
            try:
                ingest_cert.write_telemetry_tex(
                    cert_path=None,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=out_dir,
                    publication_mode=True,
                )
            finally:
                if orig_cert_env is not None:
                    os.environ["UALBF_CERT_PATH"] = orig_cert_env

            with open(os.path.join(out_dir, "telemetry.tex"), encoding="utf-8") as f:
                tel_tex = f.read()

            self.assertIn("\\newif\\ifTelemetryAvailable", tel_tex)
            self.assertIn("\\TelemetryAvailablefalse", tel_tex)
            self.assertNotIn("\\TelemetryAvailabletrue", tel_tex)
            self.assertNotIn("\\TelemetryPhaseOneTime", tel_tex)
            self.assertNotIn("\\TelemetryPhaseTwoBranches", tel_tex)
            self.assertNotIn("Apple Mac mini", tel_tex)
            self.assertIn("\\newcommand{\\TelemetryMaxLog}{43}", tel_tex)
            self.assertIn("\\newcommand{\\TelemetryMinLog}{37}", tel_tex)
            self.assertIn(
                "\\newcommand{\\VerifiedBoundHighestDisplay}{none (pending milestone verification)}",
                tel_tex,
            )
            self.assertIn(f"{sha64[:32]}\\newline {sha64[32:]}", tel_tex)

            with open(
                os.path.join(out_dir, "verification_manifest.tex"), encoding="utf-8"
            ) as f:
                verif_tex = f.read()

            self.assertIn("\\begin{longtable}", verif_tex)
            self.assertIn("\\endfirsthead", verif_tex)
            self.assertIn("\\endhead", verif_tex)
            self.assertIn("\\end{longtable}", verif_tex)
            self.assertNotIn("\\begin{table}[h]", verif_tex)
            self.assertIn(
                "UALBF.\\allowbreak{}Certificate.\\allowbreak{}Soundness.\\allowbreak{}checkShardedCert\\_\\allowbreak{}sound",
                verif_tex,
            )

    def test_verified_bound_highest_display_integer_uses_math_mode(self):
        with tempfile.TemporaryDirectory() as root_dir:
            out_dir, bounds_path, manifest_path, _, _ = self._create_publication_env(
                root_dir, highest_verified_log10=35
            )
            orig_cert_env = os.environ.pop("UALBF_CERT_PATH", None)
            try:
                ingest_cert.write_telemetry_tex(
                    cert_path=None,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=out_dir,
                    publication_mode=True,
                )
            finally:
                if orig_cert_env is not None:
                    os.environ["UALBF_CERT_PATH"] = orig_cert_env

            with open(os.path.join(out_dir, "telemetry.tex"), encoding="utf-8") as f:
                tel_tex = f.read()
            self.assertIn(
                "\\newcommand{\\VerifiedBoundHighestDisplay}{$10^{35}$}", tel_tex
            )

    def test_publication_mode_rejects_synthetic_certificate(self):
        with tempfile.TemporaryDirectory() as root_dir:
            out_dir, bounds_path, manifest_path, _, _ = self._create_publication_env(
                root_dir
            )
            cert, pub_hex = cert_util.create_signed_test_cert(
                manifest_path=manifest_path, bounds_path=bounds_path
            )
            self.assertTrue(cert["is_synthetic"])
            cert_path = os.path.join(root_dir, "synthetic_cert.json")
            with open(cert_path, "w", encoding="utf-8") as f:
                json.dump(cert, f)

            script_path = os.path.join(paper_dir, "ingest_cert.py")
            env = os.environ.copy()
            env["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
            env["PYTHONPATH"] = f"{ingest_cert.project_root}:{paper_dir}"
            proc = subprocess.run(
                [
                    sys.executable,
                    script_path,
                    "--publication-mode",
                    "--cert",
                    cert_path,
                    "--manifest",
                    manifest_path,
                    "--bounds",
                    bounds_path,
                    "--output-dir",
                    out_dir,
                ],
                cwd=root_dir,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("Synthetic test certificates", proc.stderr)
            self.assertFalse(os.path.exists(os.path.join(out_dir, "telemetry.tex")))

    def test_publication_mode_rejects_stripped_is_synthetic_signature(self):
        with tempfile.TemporaryDirectory() as root_dir:
            out_dir, bounds_path, manifest_path, _, _ = self._create_publication_env(
                root_dir
            )
            cert, pub_hex = cert_util.create_signed_test_cert(
                manifest_path=manifest_path, bounds_path=bounds_path
            )
            del cert["is_synthetic"]
            cert_path = os.path.join(root_dir, "tampered_cert.json")
            with open(cert_path, "w", encoding="utf-8") as f:
                json.dump(cert, f)

            orig_key = os.environ.get("UALBF_TRUSTED_PUBLIC_KEY")
            os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_hex
            try:
                with self.assertRaises(ingest_cert.IngestError) as cm:
                    ingest_cert.write_telemetry_tex(
                        cert_path=cert_path,
                        manifest_path=manifest_path,
                        bounds_path=bounds_path,
                        output_dir=out_dir,
                        publication_mode=True,
                    )
                self.assertIn("Invalid cryptographic signature", str(cm.exception))
            finally:
                if orig_key is None:
                    os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)
                else:
                    os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = orig_key

    def test_publication_mode_accepts_non_synthetic_cert_with_hardware_metadata(self):
        with tempfile.TemporaryDirectory() as root_dir:
            out_dir, bounds_path, manifest_path, manifest_hash, _ = (
                self._create_publication_env(root_dir)
            )
            cert = _minimal_cert(manifest_hash=manifest_hash)
            cert["host_hardware"] = "AMD EPYC 9654 (96 Cores)"
            cert["host_memory"] = "256 GB ECC DDR5"
            cert_path = os.path.join(root_dir, "real_cert.json")
            with open(cert_path, "w", encoding="utf-8") as f:
                json.dump(cert, f)

            ingest_cert.write_telemetry_tex(
                cert_path=cert_path,
                manifest_path=manifest_path,
                bounds_path=bounds_path,
                output_dir=out_dir,
                publication_mode=True,
            )

            with open(os.path.join(out_dir, "telemetry.tex"), encoding="utf-8") as f:
                tel_tex = f.read()
            self.assertIn("\\TelemetryAvailabletrue", tel_tex)
            self.assertIn(
                "\\newcommand{\\TelemetryHostHardware}{AMD EPYC 9654 (96 Cores)}",
                tel_tex,
            )
            self.assertIn(
                "\\newcommand{\\TelemetryHostMemory}{256 GB ECC DDR5}",
                tel_tex,
            )


class TestEulerCeilingMacrosAndCompliance(unittest.TestCase):
    def test_load_bounds_rejects_invalid_euler_ceiling_schema(self):
        bad_payloads = [
            {"omega_bounds": {}, "euler_ceiling": 100, "search_bounds": {}},
            {
                "omega_bounds": {},
                "euler_ceiling": {"num": 20067, "den": 10000},
                "search_bounds": {},
            },
            {
                "omega_bounds": {},
                "euler_ceiling": {
                    "num": 20067,
                    "den": 10000,
                    "div_5_coprime_3": {"num": 20067, "den": 10000},
                },
                "search_bounds": {},
            },
            {
                "omega_bounds": {},
                "euler_ceiling": {
                    "num": 20067,
                    "den": 0,
                    "div_5_coprime_3": {"num": 20067, "den": 10000},
                    "div_3": {"num": 20092, "den": 10000},
                },
                "search_bounds": {},
            },
        ]
        for payload in bad_payloads:
            with tempfile.TemporaryDirectory() as tmp_dir:
                bounds_path = os.path.join(tmp_dir, "bounds.json")
                with open(bounds_path, "w", encoding="utf-8") as f:
                    json.dump(payload, f)
                with self.assertRaises(ingest_cert.IngestError):
                    ingest_cert.load_bounds(bounds_path)

    def test_write_telemetry_tex_emits_euler_ceiling_macros(self):
        with tempfile.TemporaryDirectory() as root_dir:
            out_dir = os.path.join(root_dir, "paper")
            os.makedirs(out_dir, exist_ok=True)
            bounds_data = {
                "omega_bounds": {
                    "prasad_sunitha": {"proof_bound": 15, "engine_justified_gap": 0},
                    "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
                },
                "euler_ceiling": _minimal_euler_ceiling(),
                "search_bounds": {
                    "target_min_log10": {"value": 37},
                    "target_max_log10": {"value": 43},
                },
            }
            bounds_bytes = json.dumps(bounds_data).encode("utf-8")
            bounds_hash = hashlib.sha256(bounds_bytes).hexdigest()
            bounds_path = os.path.join(root_dir, "bounds_manifest.json")
            with open(bounds_path, "wb") as f:
                f.write(bounds_bytes)

            manifest_data = {
                "status": "verified",
                "bounds_manifest_hash": bounds_hash,
                "theorems": [
                    {
                        "name": "UALBF.QPN.AbundancyBound.qpn_totient_bound",
                        "status": "proven",
                        "checksum": "a" * 64,
                    }
                ],
            }
            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump(manifest_data, f)

            mock_verif: Any = types.ModuleType("verification_lib")
            mock_verif.validate_certificate = lambda x: x
            mock_verif.hash_tcb = lambda: "tcb_hash"
            mock_verif.hash_extension_tcb = lambda: "ext_hash"
            mock_verif.check_path_continuity = lambda x: "{}"
            with mock.patch.dict(sys.modules, {"verification_lib": mock_verif}):
                ingest_cert.write_telemetry_tex(
                    cert_path=None,
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    output_dir=out_dir,
                    publication_mode=True,
                )

            with open(os.path.join(out_dir, "telemetry.tex"), encoding="utf-8") as f:
                tel_tex = f.read()
            self.assertIn("\\newcommand{\\ManifestEulerCeilingNum}{20067}", tel_tex)
            self.assertIn("\\newcommand{\\ManifestEulerCeilingDen}{10000}", tel_tex)
            self.assertIn("\\newcommand{\\ManifestEulerCeilingRatio}{2.0067}", tel_tex)
            self.assertIn(
                "\\newcommand{\\ManifestEulerCeilingDivThreeNum}{20092}", tel_tex
            )
            self.assertIn(
                "\\newcommand{\\ManifestEulerCeilingDivThreeDen}{10000}", tel_tex
            )
            self.assertIn(
                "\\newcommand{\\ManifestEulerCeilingDivThreeRatio}{2.0092}", tel_tex
            )

    def test_manuscript_compliance_rejects_stale_and_hardcoded_euler_ceilings(self):
        with tempfile.TemporaryDirectory() as root_dir:
            bounds_path = os.path.join(root_dir, "bounds_manifest.json")
            with open(bounds_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "omega_bounds": {},
                        "euler_ceiling": _minimal_euler_ceiling(),
                        "search_bounds": {},
                    },
                    f,
                )

            for bad_literal in (
                "2.0442",
                "1.022",
                "2.0067",
                "2.0092",
                "20067",
                "20092",
            ):
                paper_dir = os.path.join(
                    root_dir, f"paper_{bad_literal.replace('.', '_')}"
                )
                os.makedirs(paper_dir, exist_ok=True)
                with open(
                    os.path.join(paper_dir, "main.tex"), "w", encoding="utf-8"
                ) as f:
                    f.write(f"Bound is {bad_literal}.\n")
                with self.assertRaises(ingest_cert.IngestError) as cm:
                    ingest_cert.check_manuscript_compliance(
                        base_dir=paper_dir, bounds_path=bounds_path
                    )
                self.assertIn(bad_literal, str(cm.exception))

            allowed_dir = os.path.join(root_dir, "paper_historical")
            os.makedirs(allowed_dir, exist_ok=True)
            with open(
                os.path.join(allowed_dir, "main.tex"), "w", encoding="utf-8"
            ) as f:
                f.write(
                    "\\begin{historicalnote}\n"
                    "Earlier drafts reported C < 1.022 and N/\\varphi(N) < 2.0442.\n"
                    "\\end{historicalnote}\n"
                    "Legacy 2.0067 note. % allow-historical-citation\n"
                    "Active macro: \\ManifestEulerCeilingRatio and \\ManifestEulerCeilingDivThreeRatio.\n"
                )
            self.assertTrue(
                ingest_cert.check_manuscript_compliance(
                    base_dir=allowed_dir, bounds_path=bounds_path
                )
            )


if __name__ == "__main__":
    unittest.main()
