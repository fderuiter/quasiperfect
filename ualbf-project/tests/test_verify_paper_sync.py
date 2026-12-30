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

import verify_paper_sync

scripts_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "scripts"))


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
            "euler_ceiling": {
                "num": 20067,
                "den": 10000,
                "div_5_coprime_3": {"num": 20067, "den": 10000},
                "div_3": {"num": 20092, "den": 10000},
            },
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
            with (
                patch.object(sys, "stdout", captured_out),
                patch.object(sys, "stderr", captured_err),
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
        with (
            patch.object(sys, "stderr", captured_err),
            patch(
                "verify_paper_sync.run_paper_unit_tests",
                side_effect=ValueError("malformed input"),
            ),
            self.assertRaises(SystemExit) as cm,
        ):
            verify_paper_sync.main([])
        self.assertEqual(cm.exception.code, 1)
        self.assertIn("malformed input", captured_err.getvalue())
        self.assertNotIn("Traceback", captured_err.getvalue())

    def test_parse_tex_macros_conflict_detection(self):
        tex = "\\newcommand{\\Foo}{1}\n\\newcommand{\\Foo}{1}\n\\newcommand{\\Foo}{2}\n"
        macros = verify_paper_sync.parse_tex_macros(tex)
        self.assertEqual(macros["Foo"], "CONFLICT:1 vs 2")

    def test_verify_paper_macro_sync_missing_manifest_or_bounds(self):
        with tempfile.TemporaryDirectory() as root_dir:
            missing_manifest = os.path.join(root_dir, "missing_proof.json")
            bounds_path = os.path.join(root_dir, "bounds_manifest.json")
            with open(bounds_path, "w", encoding="utf-8") as f:
                f.write("{}")

            err_buf = io.StringIO()
            with patch.object(sys, "stderr", err_buf):
                self.assertFalse(
                    verify_paper_sync.verify_paper_macro_sync(
                        manifest_path=missing_manifest,
                        bounds_path=bounds_path,
                        paper_directory=root_dir,
                    )
                )
            self.assertIn("manifest.json not found", err_buf.getvalue())

            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            with open(manifest_path, "w", encoding="utf-8") as f:
                f.write("{}")
            missing_bounds = os.path.join(root_dir, "missing_bounds.json")
            err_buf2 = io.StringIO()
            with patch.object(sys, "stderr", err_buf2):
                self.assertFalse(
                    verify_paper_sync.verify_paper_macro_sync(
                        manifest_path=manifest_path,
                        bounds_path=missing_bounds,
                        paper_directory=root_dir,
                    )
                )
            self.assertIn("bounds manifest not found", err_buf2.getvalue())

    def test_verify_paper_macro_sync_invalid_theorems_structures(self):
        def _write_empty_tex(_m, _b, target_dir):
            for fname in ("telemetry.tex", "verification_manifest.tex"):
                with open(os.path.join(target_dir, fname), "w", encoding="utf-8") as f:
                    f.write("")

        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)
            manifest_path, bounds_path = self._write_minimal_manifests(root_dir)

            # 1. theorems is not a list
            with open(manifest_path, encoding="utf-8") as f:
                data = json.load(f)
            data["theorems"] = "not-a-list"
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump(data, f)
            with (
                patch(
                    "verify_paper_sync.generate_paper_macros",
                    side_effect=_write_empty_tex,
                ),
                patch.object(sys, "stderr", io.StringIO()) as err_buf,
            ):
                self.assertFalse(
                    verify_paper_sync.verify_paper_macro_sync(
                        manifest_path=manifest_path,
                        bounds_path=bounds_path,
                        paper_directory=paper_dir,
                    )
                )
            self.assertIn("must be a list", err_buf.getvalue())

            # 2. non-object theorem entry
            data["theorems"] = ["not-a-dict"]
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump(data, f)
            with (
                patch(
                    "verify_paper_sync.generate_paper_macros",
                    side_effect=_write_empty_tex,
                ),
                patch.object(sys, "stderr", io.StringIO()) as err_buf,
            ):
                self.assertFalse(
                    verify_paper_sync.verify_paper_macro_sync(
                        manifest_path=manifest_path,
                        bounds_path=bounds_path,
                        paper_directory=paper_dir,
                    )
                )
            self.assertIn("non-object theorem entry", err_buf.getvalue())

            # 3. missing required key in theorem entry
            data["theorems"] = [{"name": "thm_one"}]
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump(data, f)
            with (
                patch(
                    "verify_paper_sync.generate_paper_macros",
                    side_effect=_write_empty_tex,
                ),
                patch.object(sys, "stderr", io.StringIO()) as err_buf,
            ):
                self.assertFalse(
                    verify_paper_sync.verify_paper_macro_sync(
                        manifest_path=manifest_path,
                        bounds_path=bounds_path,
                        paper_directory=paper_dir,
                    )
                )
            self.assertIn("missing required key", err_buf.getvalue())

    def test_verify_paper_macro_sync_missing_and_mismatched_status_macros(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            os.makedirs(paper_dir, exist_ok=True)
            manifest_path, bounds_path = self._write_minimal_manifests(root_dir)

            # telemetry.tex missing checksum and status macros altogether
            with open(
                os.path.join(paper_dir, "telemetry.tex"), "w", encoding="utf-8"
            ) as f:
                f.write("% empty\n")
            err_buf = io.StringIO()
            with patch.object(sys, "stderr", err_buf):
                self.assertFalse(
                    verify_paper_sync.verify_paper_macro_sync(
                        manifest_path=manifest_path,
                        bounds_path=bounds_path,
                        paper_directory=paper_dir,
                    )
                )
            self.assertIn("checksum macro", err_buf.getvalue())
            self.assertIn("status macro", err_buf.getvalue())

            # telemetry.tex with mismatched status macro
            with open(
                os.path.join(paper_dir, "telemetry.tex"), "w", encoding="utf-8"
            ) as f:
                f.write("\\newcommand{\\HashThmOne}{expected_abc}\n")
                f.write("\\newcommand{\\HashThmOneStatus}{unproven}\n")
            err_buf2 = io.StringIO()
            with patch.object(sys, "stderr", err_buf2):
                self.assertFalse(
                    verify_paper_sync.verify_paper_macro_sync(
                        manifest_path=manifest_path,
                        bounds_path=bounds_path,
                        paper_directory=paper_dir,
                    )
                )
            self.assertIn("is 'unproven', but expected 'proven'", err_buf2.getvalue())

    def test_run_verify_update_and_failure_short_circuits(self):
        # 1. --update path + all checks passing
        with (
            patch("verify_paper_sync.generate_paper_macros") as gen_mock,
            patch("verify_paper_sync.run_paper_unit_tests", return_value=True),
            patch("verify_paper_sync.verify_paper_macro_sync", return_value=True),
            patch(
                "verify_paper_sync.verify_manuscript_prose_compliance",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.verify_milestone_theorem_citations",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.verify_manifest_module_coverage",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.validate_paper.validate_paper_sources",
                return_value=True,
            ),
        ):
            self.assertEqual(verify_paper_sync._run_verify(["--update"]), 0)
            gen_mock.assert_called_once()

        # 2. unit tests fail
        with patch("verify_paper_sync.run_paper_unit_tests", return_value=False):
            self.assertEqual(verify_paper_sync._run_verify([]), 1)

        # 3. macro sync fails
        with (
            patch("verify_paper_sync.run_paper_unit_tests", return_value=True),
            patch("verify_paper_sync.verify_paper_macro_sync", return_value=False),
        ):
            self.assertEqual(verify_paper_sync._run_verify([]), 1)

        # 4. prose compliance fails
        with (
            patch("verify_paper_sync.run_paper_unit_tests", return_value=True),
            patch("verify_paper_sync.verify_paper_macro_sync", return_value=True),
            patch(
                "verify_paper_sync.verify_manuscript_prose_compliance",
                return_value=False,
            ),
        ):
            self.assertEqual(verify_paper_sync._run_verify([]), 1)

        # 4b. milestone theorem citations fail
        with (
            patch("verify_paper_sync.run_paper_unit_tests", return_value=True),
            patch("verify_paper_sync.verify_paper_macro_sync", return_value=True),
            patch(
                "verify_paper_sync.verify_manuscript_prose_compliance",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.verify_milestone_theorem_citations",
                return_value=False,
            ),
        ):
            self.assertEqual(verify_paper_sync._run_verify([]), 1)

        # 4c. manifest module coverage fails
        with (
            patch("verify_paper_sync.run_paper_unit_tests", return_value=True),
            patch("verify_paper_sync.verify_paper_macro_sync", return_value=True),
            patch(
                "verify_paper_sync.verify_manuscript_prose_compliance",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.verify_milestone_theorem_citations",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.verify_manifest_module_coverage",
                return_value=False,
            ),
        ):
            self.assertEqual(verify_paper_sync._run_verify([]), 1)

        # 5. validate_paper_sources fails
        with (
            patch("verify_paper_sync.run_paper_unit_tests", return_value=True),
            patch("verify_paper_sync.verify_paper_macro_sync", return_value=True),
            patch(
                "verify_paper_sync.verify_manuscript_prose_compliance",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.verify_milestone_theorem_citations",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.verify_manifest_module_coverage",
                return_value=True,
            ),
            patch(
                "verify_paper_sync.validate_paper.validate_paper_sources",
                return_value=False,
            ),
        ):
            self.assertEqual(verify_paper_sync._run_verify([]), 1)

    def test_verify_milestone_theorem_citations_positive_and_negative(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            sections_dir = os.path.join(paper_dir, "sections")
            os.makedirs(sections_dir, exist_ok=True)
            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            milestones = (
                "UALBF.QPN.Div3Omega8.checkDiv3Omega8_sound",
                "UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_19",
            )
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "theorems": [
                            {"name": m, "status": "proven", "checksum": "a" * 64}
                            for m in milestones
                        ]
                    },
                    f,
                )

            tex_path = os.path.join(sections_dir, "02_math.tex")
            with open(tex_path, "w", encoding="utf-8") as f:
                f.write(
                    "See \\texttt{checkDiv3Omega8\\_\\allowbreak{}sound} and "
                    "\\texttt{qpn\\_two\\_mul\\_add\\_one\\_prime\\_factor\\_ge\\_19}.\n"
                )

            self.assertTrue(
                verify_paper_sync.verify_milestone_theorem_citations(
                    manifest_path=manifest_path,
                    paper_directory=paper_dir,
                    milestone_theorems=milestones,
                )
            )

            # Negative test: omit one milestone theorem from paper prose
            with open(tex_path, "w", encoding="utf-8") as f:
                f.write("See \\texttt{checkDiv3Omega8\\_sound}.\n")

            captured_err = io.StringIO()
            with patch.object(sys, "stderr", captured_err):
                ok = verify_paper_sync.verify_milestone_theorem_citations(
                    manifest_path=manifest_path,
                    paper_directory=paper_dir,
                    milestone_theorems=milestones,
                )
            self.assertFalse(ok)
            self.assertIn(
                "qpn_two_mul_add_one_prime_factor_ge_19", captured_err.getvalue()
            )

    def test_verify_manifest_module_coverage_positive_and_negative(self):
        with tempfile.TemporaryDirectory() as root_dir:
            paper_dir = os.path.join(root_dir, "paper")
            sections_dir = os.path.join(paper_dir, "sections")
            os.makedirs(sections_dir, exist_ok=True)
            manifest_path = os.path.join(root_dir, "proof_manifest.json")
            with open(manifest_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "theorems": [
                            {
                                "name": "NumberTheory.Zsigmondy.sigma_prime_pow_omega_ge_tau_sub_one",
                                "file": "UALBF/Pure/Zsigmondy.lean",
                                "status": "proven",
                                "checksum": "a" * 64,
                            },
                            {
                                "name": "UALBF.Certificate.WitnessSoundness.checkPrimalityCert_sound",
                                "file": "UALBF/Certificate/WitnessSoundness.lean",
                                "status": "proven",
                                "checksum": "b" * 64,
                            },
                        ]
                    },
                    f,
                )

            tex_path = os.path.join(sections_dir, "02_math.tex")
            with open(tex_path, "w", encoding="utf-8") as f:
                f.write(
                    "Modules \\texttt{Pure/\\allowbreak{}Zsigmondy.\\allowbreak{}lean} and "
                    "\\texttt{Certificate/\\allowbreak{}WitnessSoundness.\\allowbreak{}lean}.\n"
                )

            self.assertTrue(
                verify_paper_sync.verify_manifest_module_coverage(
                    manifest_path=manifest_path,
                    paper_directory=paper_dir,
                )
            )

            # Negative test: omit one module
            with open(tex_path, "w", encoding="utf-8") as f:
                f.write("Only \\texttt{Pure/Zsigmondy.lean} cited.\n")

            captured_err = io.StringIO()
            with patch.object(sys, "stderr", captured_err):
                ok = verify_paper_sync.verify_manifest_module_coverage(
                    manifest_path=manifest_path,
                    paper_directory=paper_dir,
                )
            self.assertFalse(ok)
            self.assertIn(
                "UALBF/Certificate/WitnessSoundness.lean", captured_err.getvalue()
            )

    def test_is_auxiliary_manifest_module_coprime3_omega10_shards(self):
        self.assertTrue(
            verify_paper_sync._is_auxiliary_manifest_module(
                "QuasiperfectCerts/Coprime3Omega10CertAssembly.lean"
            )
        )
        self.assertTrue(
            verify_paper_sync._is_auxiliary_manifest_module(
                "QuasiperfectCerts/Coprime3Omega10CertShard0.lean"
            )
        )
        self.assertTrue(
            verify_paper_sync._is_auxiliary_manifest_module(
                "QuasiperfectCerts/Coprime3Omega10CertShard11.lean"
            )
        )
        self.assertTrue(
            verify_paper_sync._is_auxiliary_manifest_module(
                "QuasiperfectCerts/HagisCohenCert1.lean"
            )
        )
        self.assertFalse(
            verify_paper_sync._is_auxiliary_manifest_module(
                "Quasiperfect/Coprime3Omega10CertShard0.lean"
            )
        )
        self.assertFalse(
            verify_paper_sync._is_auxiliary_manifest_module(
                "Quasiperfect/HagisCohenCert1.lean"
            )
        )


if __name__ == "__main__":
    unittest.main()
