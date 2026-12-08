"""Unit and CLI tests for ualbf-project/scripts/verify_paper_sync.py."""

import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

scripts_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "scripts"))
if scripts_dir not in sys.path:
    sys.path.insert(0, scripts_dir)

import verify_paper_sync  # noqa: E402


class TestVerifyPaperSyncCLI(unittest.TestCase):
    def _run_cli(self, args, cwd):
        script_path = os.path.join(scripts_dir, "verify_paper_sync.py")
        return subprocess.run(
            [sys.executable, script_path, *args],
            cwd=cwd,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_parse_args_default_and_update(self):
        default_args = verify_paper_sync.parse_args([])
        self.assertFalse(default_args.update)

        update_args = verify_paper_sync.parse_args(["--update"])
        self.assertTrue(update_args.update)

    def test_cli_help_exits_zero_with_no_side_effects(self):
        for flag in ("--help", "-h"):
            with tempfile.TemporaryDirectory() as tmp_dir:
                proc = self._run_cli([flag], cwd=tmp_dir)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertIn("usage:", proc.stdout.lower())
                self.assertIn("--update", proc.stdout)
                self.assertEqual(os.listdir(tmp_dir), [])

    def test_cli_unknown_flag_exits_two_without_running_checks(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            proc = self._run_cli(["--bogus"], cwd=tmp_dir)
            self.assertEqual(proc.returncode, 2)
            self.assertIn("unrecognized arguments", proc.stderr.lower())
            self.assertEqual(os.listdir(tmp_dir), [])

    def _write_minimal_manifests(self, root_dir):
        bounds_data = {
            "omega_bounds": {
                "prasad_sunitha": {"proof_bound": 15, "engine_justified_gap": 0},
                "hagis1982": {"proof_bound": 7, "engine_justified_gap": 0},
            },
            "euler_ceiling": 100,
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
                {"name": "thm_one", "status": "proven", "checksum": "expected_abc"}
            ],
        }
        manifest_path = os.path.join(root_dir, "proof_manifest.json")
        with open(manifest_path, "w", encoding="utf-8") as f:
            json.dump(manifest_data, f)
        return manifest_path, bounds_path

    def test_fresh_checkout_without_telemetry_or_verification_manifest_passes(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)
            manifest_path, bounds_path = self._write_minimal_manifests(root_dir)

            captured_out = io.StringIO()
            captured_err = io.StringIO()
            with patch.object(sys, "stdout", captured_out), patch.object(
                sys, "stderr", captured_err
            ):
                ok = verify_paper_sync.verify_paper_macro_sync(
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    paper_directory=paper_dir,
                )

            self.assertTrue(ok, captured_err.getvalue())
            self.assertIn(
                "not present; checking the generated macros", captured_out.getvalue()
            )
            self.assertFalse(os.path.exists(os.path.join(paper_dir, "telemetry.tex")))
            self.assertFalse(
                os.path.exists(os.path.join(paper_dir, "verification_manifest.tex"))
            )

    def test_fresh_checkout_prose_compliance_without_telemetry_on_disk(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)
            manifest_path, bounds_path = self._write_minimal_manifests(root_dir)
            with open(os.path.join(paper_dir, "main.tex"), "w", encoding="utf-8") as f:
                f.write(
                    "\\section{Intro}\nClean prose referencing \\TelemetryMaxLog.\n"
                )

            ok = verify_paper_sync.verify_manuscript_prose_compliance(
                paper_directory=paper_dir,
                bounds_path=bounds_path,
                manifest_path=manifest_path,
            )
            self.assertTrue(ok)
            self.assertFalse(os.path.exists(os.path.join(paper_dir, "telemetry.tex")))

    def test_out_of_sync_macros_report_stderr_and_update_hint(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)
            manifest_path, bounds_path = self._write_minimal_manifests(root_dir)

            # Write stale telemetry.tex
            with open(
                os.path.join(paper_dir, "telemetry.tex"), "w", encoding="utf-8"
            ) as f:
                f.write("\\newcommand{\\HashThmOne}{stale_xyz}\n")
                f.write("\\newcommand{\\HashThmOneStatus}{proven}\n")

            captured_err = io.StringIO()
            with patch.object(sys, "stderr", captured_err):
                ok = verify_paper_sync.verify_paper_macro_sync(
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    paper_directory=paper_dir,
                )

            self.assertFalse(ok)
            err_text = captured_err.getvalue()
            self.assertIn("out of sync", err_text)
            self.assertIn("--update", err_text)
            self.assertIn("HashThmOne", err_text)

    def test_stale_verification_manifest_without_telemetry_fails(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)
            manifest_path, bounds_path = self._write_minimal_manifests(root_dir)

            # Write stale verification_manifest.tex while telemetry.tex is absent
            with open(
                os.path.join(paper_dir, "verification_manifest.tex"),
                "w",
                encoding="utf-8",
            ) as f:
                f.write("% stale verification table\n")

            captured_err = io.StringIO()
            with patch.object(sys, "stderr", captured_err):
                ok = verify_paper_sync.verify_paper_macro_sync(
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    paper_directory=paper_dir,
                )

            self.assertFalse(ok)
            self.assertIn("verification_manifest.tex", captured_err.getvalue())

    def test_malformed_manifest_json_reports_stderr_without_traceback(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)
            with open(
                os.path.join(paper_dir, "telemetry.tex"), "w", encoding="utf-8"
            ) as f:
                f.write("\\newcommand{\\TelemetryMaxLog}{37}\n")

            bounds_path = os.path.join(root_dir, "bounds_manifest.json")
            with open(bounds_path, "w", encoding="utf-8") as f:
                f.write("{}")

            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            with open(manifest_path, "w", encoding="utf-8") as f:
                f.write("{broken json")

            captured_err = io.StringIO()
            with patch.object(sys, "stderr", captured_err):
                ok = verify_paper_sync.verify_paper_macro_sync(
                    manifest_path=manifest_path,
                    bounds_path=bounds_path,
                    paper_directory=paper_dir,
                )
            self.assertFalse(ok)
            err_text = captured_err.getvalue()
            self.assertTrue(err_text.strip())
            self.assertNotIn("Traceback", err_text)

    def test_main_wraps_errors_via_run_cli_without_traceback(self):
        captured_err = io.StringIO()
        with patch.object(sys, "stderr", captured_err):
            with patch(
                "verify_paper_sync.run_paper_unit_tests",
                side_effect=ValueError("malformed input"),
            ):
                with self.assertRaises(SystemExit) as cm:
                    verify_paper_sync.main([])
        self.assertEqual(cm.exception.code, 1)
        self.assertIn("malformed input", captured_err.getvalue())
        self.assertNotIn("Traceback", captured_err.getvalue())


if __name__ == "__main__":
    unittest.main()
