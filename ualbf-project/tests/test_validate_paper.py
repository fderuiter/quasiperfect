"""
Unit tests for ualbf-project/scripts/validate_paper.py
======================================================
Tests label extraction, reference resolution, missing input detection, citation checks,
code file reference verification, line stripping, and CLI execution.
"""

import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import cert_util
import validate_paper

scripts_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "scripts"))


class TestValidatePaperUnit(unittest.TestCase):
    def test_find_project_roots_default(self):
        p_dir, r_root = validate_paper.find_project_roots()
        self.assertTrue(os.path.exists(p_dir))
        self.assertTrue(os.path.exists(r_root))

    def test_find_project_roots_custom(self):
        p_dir, r_root = validate_paper.find_project_roots("/tmp/paper", "/tmp/repo")
        self.assertEqual(p_dir, "/tmp/paper")
        self.assertEqual(r_root, "/tmp/repo")

    def test_find_project_roots_no_manifest(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            script_path = os.path.join(tmp_dir, "scripts", "validate_paper.py")
            os.makedirs(os.path.dirname(script_path), exist_ok=True)
            with patch.object(validate_paper, "__file__", script_path):
                p_dir, r_root = validate_paper.find_project_roots(None, None)
                self.assertEqual(r_root, tmp_dir)

    def test_strip_tex_line(self):
        # Code block begin
        cleaned, in_code = validate_paper.strip_tex_line("\\begin{lstlisting}", False)
        self.assertEqual(cleaned, "")
        self.assertTrue(in_code)

        # Inside code block
        cleaned, in_code = validate_paper.strip_tex_line("code line", True)
        self.assertEqual(cleaned, "")
        self.assertTrue(in_code)

        # Code block end
        cleaned, in_code = validate_paper.strip_tex_line("\\end{lstlisting}", True)
        self.assertEqual(cleaned, "")
        self.assertFalse(in_code)

        # Comment line
        cleaned, in_code = validate_paper.strip_tex_line("% comment", False)
        self.assertEqual(cleaned, "")
        self.assertFalse(in_code)

        # Inline comment
        cleaned, in_code = validate_paper.strip_tex_line("text % comment", False)
        self.assertEqual(cleaned, "text ")
        self.assertFalse(in_code)

        # Escaped percent
        cleaned, in_code = validate_paper.strip_tex_line("50\\% value", False)
        self.assertEqual(cleaned, "50\\% value")
        self.assertFalse(in_code)

    def test_extract_paper_labels_nonexistent_dir(self):
        labels = validate_paper.extract_paper_labels("/nonexistent/path/paper")
        self.assertEqual(labels, set())

    def test_extract_paper_labels_unreadable_file(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            fpath = os.path.join(tmp_dir, "test.tex")
            with open(fpath, "w", encoding="utf-8") as f:
                f.write("\\label{lbl1}\n")
            with patch("builtins.open", side_effect=PermissionError("Denied")):
                labels = validate_paper.extract_paper_labels(tmp_dir)
                self.assertEqual(labels, set())

    def test_extract_paper_labels_success(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            fpath = os.path.join(tmp_dir, "section.tex")
            with open(fpath, "w", encoding="utf-8") as f:
                f.write(
                    "\\section{Sec}\n\\label{sec:one}\n\\label{ sec:two }\n\\label{}\n"
                )
            labels = validate_paper.extract_paper_labels(tmp_dir)
            self.assertEqual(labels, {"sec:one", "sec:two"})

    def test_extract_bib_keys_nonexistent_dir(self):
        keys = validate_paper.extract_bib_keys("/nonexistent/path/paper")
        self.assertEqual(keys, set())

    def test_extract_bib_keys_unreadable_file(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            fpath = os.path.join(tmp_dir, "refs.bib")
            with open(fpath, "w", encoding="utf-8") as f:
                f.write("@article{key1,\nauthor={Author}\n}\n")
            with patch("builtins.open", side_effect=PermissionError("Denied")):
                keys = validate_paper.extract_bib_keys(tmp_dir)
                self.assertEqual(keys, set())

    def test_extract_bib_keys_success(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            fpath = os.path.join(tmp_dir, "refs.bib")
            with open(fpath, "w", encoding="utf-8") as f:
                f.write("@article{cattaneo1951,\n}\n@inproceedings{ hagis1982 ,\n}\n")
            keys = validate_paper.extract_bib_keys(tmp_dir)
            self.assertEqual(keys, {"cattaneo1951", "hagis1982"})

    def test_extract_paper_refs_nonexistent_dir(self):
        res = validate_paper.extract_paper_refs("/nonexistent/path/paper")
        self.assertEqual(res, {"inputs": [], "refs": [], "cites": [], "code_files": []})

    def test_extract_paper_refs_unreadable_file(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            fpath = os.path.join(tmp_dir, "test.tex")
            with open(fpath, "w", encoding="utf-8") as f:
                f.write("\\input{sub}\n")
            with patch("builtins.open", side_effect=PermissionError("Denied")):
                res = validate_paper.extract_paper_refs(tmp_dir)
                self.assertEqual(
                    res, {"inputs": [], "refs": [], "cites": [], "code_files": []}
                )

    def test_extract_paper_refs_success(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            fpath = os.path.join(tmp_dir, "main.tex")
            with open(fpath, "w", encoding="utf-8") as f:
                f.write(
                    "\\input{sec1}\n"
                    "See \\cref{sec:one, sec:two} and \\Cref{sec:one} or \\pageref{sec:one} or \\autoref{sec:two}.\n"
                    "Cited \\cite[p. 10]{cattaneo1951, hagis1982}.\n"
                    "Code in Pure/RationalBounds.lean and lean_ffi.rs.\n"
                )
            res = validate_paper.extract_paper_refs(tmp_dir)
            self.assertEqual(len(res["inputs"]), 1)
            self.assertEqual(res["inputs"][0][2], "sec1")
            self.assertEqual(len(res["refs"]), 5)
            self.assertEqual(len(res["cites"]), 2)
            self.assertIn("Pure/RationalBounds.lean", [c[2] for c in res["code_files"]])
            self.assertIn("lean_ffi.rs", [c[2] for c in res["code_files"]])

    def test_is_valid_code_file_path_base_and_search(self):
        with tempfile.TemporaryDirectory() as repo_dir:
            ualbf = os.path.join(repo_dir, "ualbf-project")
            lean_dir = os.path.join(ualbf, "lean4-proofs", "UALBF", "Pure")
            os.makedirs(lean_dir, exist_ok=True)
            target_file = os.path.join(lean_dir, "RationalBounds.lean")
            with open(target_file, "w", encoding="utf-8") as f:
                f.write("-- Lean code\n")

            # Match via candidate base
            self.assertTrue(
                validate_paper.is_valid_code_file_path(
                    "Pure/RationalBounds.lean", repo_dir, ualbf
                )
            )

            # Match via filename search
            self.assertTrue(
                validate_paper.is_valid_code_file_path(
                    "RationalBounds.lean", repo_dir, ualbf
                )
            )

            # Nonexistent path
            self.assertFalse(
                validate_paper.is_valid_code_file_path(
                    "NonExistent.lean", repo_dir, ualbf
                )
            )

    def test_validate_paper_sources_nonexistent_paper_dir(self):
        self.assertFalse(
            validate_paper.validate_paper_sources(
                "/nonexistent/paper", "/nonexistent/repo"
            )
        )

    def test_validate_paper_sources_failures(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            p_dir = os.path.join(tmp_dir, "paper")
            r_dir = tmp_dir
            os.makedirs(p_dir, exist_ok=True)

            # Write .bib
            with open(os.path.join(p_dir, "refs.bib"), "w", encoding="utf-8") as f:
                f.write("@article{valid_cite, author={A}}\n")

            # Write .tex with broken \input, broken \ref, broken \cite, broken code ref
            with open(os.path.join(p_dir, "main.tex"), "w", encoding="utf-8") as f:
                f.write(
                    "\\label{lbl_ok}\n"
                    "\\input{missing_section}\n"
                    "\\ref{lbl_broken}\n"
                    "\\cite{broken_cite}\n"
                    "Code in MissingFile.lean\n"
                )

            self.assertFalse(validate_paper.validate_paper_sources(p_dir, r_dir))

    def test_validate_paper_sources_success(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            p_dir = os.path.join(tmp_dir, "paper")
            r_dir = tmp_dir
            os.makedirs(p_dir, exist_ok=True)

            # Create input target file
            with open(os.path.join(p_dir, "sub.tex"), "w", encoding="utf-8") as f:
                f.write("\\label{lbl_sub}\n")

            # Create code file
            code_file = os.path.join(r_dir, "ualbf-project", "Sample.lean")
            os.makedirs(os.path.dirname(code_file), exist_ok=True)
            with open(code_file, "w", encoding="utf-8") as f:
                f.write("-- Sample\n")

            # Create .bib file
            with open(os.path.join(p_dir, "refs.bib"), "w", encoding="utf-8") as f:
                f.write("@article{cite_ok, author={A}}\n")

            # Create main.tex
            with open(os.path.join(p_dir, "main.tex"), "w", encoding="utf-8") as f:
                f.write(
                    "\\input{sub}\n"
                    "See \\cref{lbl_sub}.\n"
                    "Reference \\cite{cite_ok}.\n"
                    "Code in Sample.lean.\n"
                )

            self.assertTrue(validate_paper.validate_paper_sources(p_dir, r_dir))

    def test_main_cli(self):
        with (
            patch.object(sys, "argv", ["validate_paper.py"]),
            patch("validate_paper.validate_paper_sources", return_value=True),
            self.assertRaises(SystemExit) as cm,
        ):
            validate_paper.main()
        self.assertEqual(cm.exception.code, 0)

        with (
            patch.object(sys, "argv", ["validate_paper.py", "/p_dir", "/r_root"]),
            patch("validate_paper.validate_paper_sources", return_value=False),
            self.assertRaises(SystemExit) as cm,
        ):
            validate_paper.main()
        self.assertEqual(cm.exception.code, 1)

    def test_cli_help_exits_zero_with_no_side_effects(self):
        script_path = os.path.join(scripts_dir, "validate_paper.py")
        for flag in ("--help", "-h"):
            with tempfile.TemporaryDirectory() as tmp_dir:
                proc = subprocess.run(
                    [sys.executable, script_path, flag],
                    cwd=tmp_dir,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertIn("usage:", proc.stdout.lower())
                self.assertIn("paper_dir", proc.stdout)
                self.assertEqual(os.listdir(tmp_dir), [])

    def test_cli_unknown_flag_exits_two(self):
        script_path = os.path.join(scripts_dir, "validate_paper.py")
        with tempfile.TemporaryDirectory() as tmp_dir:
            proc = subprocess.run(
                [sys.executable, script_path, "--bogus"],
                cwd=tmp_dir,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 2)
            self.assertIn("unrecognized arguments", proc.stderr.lower())
            self.assertEqual(os.listdir(tmp_dir), [])

    def test_cli_unexpected_value_error_exits_one_without_traceback(self):
        with (
            patch.object(sys, "argv", ["validate_paper.py"]),
            patch(
                "validate_paper.validate_paper_sources",
                side_effect=ValueError("corrupt paper manifest"),
            ),
        ):
            with self.assertRaises(SystemExit) as cm:
                validate_paper.main()
            self.assertEqual(cm.exception.code, 1)

    def test_validate_paper_theorem_names_valid_and_unknown(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            p_dir = os.path.join(tmp_dir, "paper")
            lean_dir = os.path.join(
                tmp_dir, "ualbf-project", "lean4-proofs", "UALBF", "Pure"
            )
            os.makedirs(p_dir, exist_ok=True)
            os.makedirs(lean_dir, exist_ok=True)

            with open(
                os.path.join(lean_dir, "Sample.lean"), "w", encoding="utf-8"
            ) as f:
                f.write("theorem lemma_real_helper : True := trivial\n")

            manifest_path = os.path.join(
                tmp_dir, "ualbf-project", "proof_manifest.json"
            )
            with open(manifest_path, "w", encoding="utf-8") as f:
                f.write(
                    '{"theorems": [{"name": "UALBF.QPN.Sample.qpn_real_bound", "status": "proven", "checksum": "x"}]}'
                )

            tex_path = os.path.join(p_dir, "main.tex")
            with open(tex_path, "w", encoding="utf-8") as f:
                f.write(
                    "See \\texttt{lemma\\_real\\_helper} and `qpn_real_bound` "
                    "and \\texttt{UALBF.QPN.Sample.qpn\\_real\\_bound}.\n"
                )
            self.assertTrue(validate_paper.validate_paper_sources(p_dir, tmp_dir))

            with open(tex_path, "a", encoding="utf-8") as f:
                f.write("Bogus `lemma_does_not_exist` reference.\n")
            self.assertFalse(validate_paper.validate_paper_sources(p_dir, tmp_dir))

    def test_generated_verification_manifest_labels_when_absent_vs_present(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            p_dir = os.path.join(tmp_dir, "paper")
            os.makedirs(p_dir, exist_ok=True)
            tex_path = os.path.join(p_dir, "main.tex")
            with open(tex_path, "w", encoding="utf-8") as f:
                f.write(
                    "\\input{verification_manifest}\n"
                    "See \\cref{tab:module_manifest} and \\cref{tab:verification_manifest}.\n"
                )

            # On a clean checkout without verification_lib, verification_manifest.tex is absent.
            self.assertTrue(validate_paper.validate_paper_sources(p_dir, tmp_dir))

            # If verification_manifest.tex IS present, it must actually define the label.
            with open(
                os.path.join(p_dir, "verification_manifest.tex"),
                "w",
                encoding="utf-8",
            ) as f:
                f.write("% intentionally missing labels\n")
            self.assertFalse(validate_paper.validate_paper_sources(p_dir, tmp_dir))

    def test_manifests_present_without_verification_lib_falls_back_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp_dir:
            p_dir = os.path.join(tmp_dir, "paper")
            os.makedirs(p_dir, exist_ok=True)
            with open(
                os.path.join(tmp_dir, "proof_manifest.json"), "w", encoding="utf-8"
            ) as f:
                f.write('{"status": "verified", "theorems": []}\n')
            with open(
                os.path.join(tmp_dir, "bounds_manifest.json"), "w", encoding="utf-8"
            ) as f:
                f.write(
                    '{"omega_bounds": {}, "euler_ceiling": 100, "search_bounds": {}}\n'
                )
            with open(os.path.join(p_dir, "main.tex"), "w", encoding="utf-8") as f:
                f.write(
                    "\\input{telemetry}\n"
                    "\\input{verification_manifest}\n"
                    "See \\cref{tab:module_manifest} and \\cref{tab:verification_manifest}.\n"
                )

            with patch.object(cert_util, "_has_verification_lib", False):
                self.assertTrue(validate_paper.validate_paper_sources(p_dir, tmp_dir))


if __name__ == "__main__":
    unittest.main()
