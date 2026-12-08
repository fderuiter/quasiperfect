"""
Unit Test Suite for Centralized Build Environment Manifest and Validation
==========================================================================

Verifies:
1. Schema validation of env_manifest.json against env_manifest.schema.json.
2. Runtime typed environment variable accessors (get_env_var, require_env_var).
3. Immediate execution halt when deprecated bypass flags are present in os.environ.
4. Static AST scanning in validate_docs.py catching unregistered environment accesses.
5. Documentation alignment checking for active environment variables in TCB.md / README.md.
"""

import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

# Ensure ualbf-project root and scripts are in sys.path
project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
scripts_dir = os.path.join(project_root, "scripts")
if project_root not in sys.path:
    sys.path.insert(0, project_root)
if scripts_dir not in sys.path:
    sys.path.insert(0, scripts_dir)

import auditor
import env_util
import validate_docs


class TestEnvManifestAndUtil(unittest.TestCase):
    def setUp(self):
        self.repo_root = env_util.find_repo_root()

    def test_env_manifest_exists_and_validates_against_schema(self):
        manifest_path = os.path.join(self.repo_root, "env_manifest.json")
        schema_path = os.path.join(self.repo_root, "env_manifest.schema.json")

        self.assertTrue(os.path.exists(manifest_path), "env_manifest.json must exist")
        self.assertTrue(
            os.path.exists(schema_path), "env_manifest.schema.json must exist"
        )

        manifest, schema = env_util.load_manifest_and_schema(manifest_path, schema_path)
        self.assertIsInstance(manifest, dict)
        self.assertIn("UALBF_TRUSTED_PUBLIC_KEY", manifest)
        self.assertIn("ALLOW_UNVERIFIED_BUILD", manifest)

    def test_schema_validation_rejects_invalid_manifest(self):
        invalid_manifest = {
            "INVALID_VAR": {
                "type": "invalid_type",
                "default": None,
                "status": "active",
                "description": "Test",
            }
        }
        schema = env_util.load_manifest_and_schema()[1]
        with self.assertRaises(ValueError):
            env_util.validate_manifest_schema(invalid_manifest, schema)

    def test_get_env_var_defaults_and_types(self):
        with mock.patch.dict(os.environ, {}, clear=True):
            # Test default values
            self.assertEqual(env_util.get_env_var("UALBF_MAX_CERT_SIZE_MB"), 10.0)
            self.assertEqual(env_util.get_env_var("UALBF_SIEVE_LIMIT"), 0)
            self.assertEqual(env_util.get_env_var("UALBF_TARGET_MIN_LOG10"), 37)
            self.assertEqual(env_util.get_env_var("UALBF_TARGET_MAX_LOG10"), 43)
            self.assertIsNone(env_util.get_env_var("UALBF_THREADS"))
            self.assertIsNone(env_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY"))

        with mock.patch.dict(
            os.environ,
            {
                "UALBF_MAX_CERT_SIZE_MB": "25.5",
                "MOCK_LEAN": "1",
                "UALBF_SIEVE_LIMIT": "500000",
                "UALBF_THREADS": "4",
                "UALBF_TRUSTED_PUBLIC_KEY": "1234567890abcdef",
            },
            clear=True,
        ):
            self.assertEqual(env_util.get_env_var("UALBF_MAX_CERT_SIZE_MB"), 25.5)
            self.assertTrue(env_util.get_env_var("MOCK_LEAN"))
            self.assertEqual(env_util.get_env_var("UALBF_SIEVE_LIMIT"), 500000)
            self.assertEqual(env_util.get_env_var("UALBF_THREADS"), 4)
            self.assertEqual(
                env_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY"), "1234567890abcdef"
            )

        with mock.patch.dict(os.environ, {"UALBF_THREADS": "invalid"}, clear=True):
            with self.assertRaises(ValueError):
                env_util.get_env_var("UALBF_THREADS")

    def test_require_env_var(self):
        with mock.patch.dict(
            os.environ, {"UALBF_TRUSTED_PUBLIC_KEY": "abcd"}, clear=True
        ):
            val = env_util.require_env_var("UALBF_TRUSTED_PUBLIC_KEY")
            self.assertEqual(val, "abcd")

        with mock.patch.dict(os.environ, {}, clear=True):
            with self.assertRaises(ValueError):
                env_util.require_env_var("UALBF_TRUSTED_PUBLIC_KEY")

    def test_unregistered_variable_raises_error(self):
        with self.assertRaises(ValueError):
            env_util.get_env_var("NON_EXISTENT_VAR_12345")

    def test_deprecated_flags_halt_execution(self):
        for deprecated_flag in [
            "ALLOW_UNVERIFIED_BUILD",
            "UALBF_SKIP_VALIDATION",
            "UALBF_DUMMY_PAPER_CI",
        ]:
            with mock.patch.dict(os.environ, {deprecated_flag: "1"}, clear=True):
                with self.assertRaises(SystemExit) as cm:
                    env_util.check_deprecated_env_vars()
                self.assertEqual(cm.exception.code, 1)

    def test_static_ast_scanner_and_doc_alignment(self):
        self.assertTrue(validate_docs.validate_env_manifest(self.repo_root))
        self.assertTrue(validate_docs.validate_env_bounds_alignment(self.repo_root))
        self.assertTrue(validate_docs.validate_env_vars(self.repo_root))
        self.assertTrue(validate_docs.validate_env_docs_alignment(self.repo_root))

    def test_rust_env_var_scanner_rejects_unregistered_variable(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_root = Path(tmpdir)
            shutil.copy2(
                os.path.join(self.repo_root, "env_manifest.json"),
                tmp_root / "env_manifest.json",
            )
            rust_src = tmp_root / "ualbf-project" / "rust-engine" / "src"
            rust_src.mkdir(parents=True, exist_ok=True)
            (rust_src / "policy.rs").write_text(
                'fn f() { let _ = std::env::var("UALBF_UNREGISTERED_RUST_TEST_VAR"); }\n',
                encoding="utf-8",
            )
            self.assertFalse(validate_docs.validate_env_vars(str(tmp_root)))

    def test_env_bounds_alignment_rejects_mismatched_default(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_root = Path(tmpdir)
            with open(
                os.path.join(self.repo_root, "env_manifest.json"),
                "r",
                encoding="utf-8",
            ) as f:
                manifest = json.load(f)
            manifest["UALBF_TARGET_MIN_LOG10"]["default"] = 35
            (tmp_root / "env_manifest.json").write_text(
                json.dumps(manifest, indent=2), encoding="utf-8"
            )
            ualbf_dir = tmp_root / "ualbf-project"
            ualbf_dir.mkdir(parents=True, exist_ok=True)
            shutil.copy2(
                os.path.join(self.repo_root, "ualbf-project", "bounds_manifest.json"),
                ualbf_dir / "bounds_manifest.json",
            )
            self.assertFalse(validate_docs.validate_env_bounds_alignment(str(tmp_root)))

    def test_env_docs_alignment_detects_table_drift_and_sync_fixes_it(self):
        import export_lean_specs

        readme_live = Path(self.repo_root) / "README.md"
        tcb_live = Path(self.repo_root) / "ualbf-project" / "TCB.md"
        self.assertNotIn("ENV_TABLE_README", readme_live.read_text(encoding="utf-8"))
        self.assertNotIn("ENV_TABLE_TCB", tcb_live.read_text(encoding="utf-8"))

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_root = Path(tmpdir)
            shutil.copy2(
                os.path.join(self.repo_root, "env_manifest.json"),
                tmp_root / "env_manifest.json",
            )
            shutil.copy2(readme_live, tmp_root / "README.md")
            ualbf_dir = tmp_root / "ualbf-project"
            ualbf_dir.mkdir(parents=True, exist_ok=True)
            shutil.copy2(tcb_live, ualbf_dir / "TCB.md")

            readme_before = (tmp_root / "README.md").read_text(encoding="utf-8")
            tcb_before = (ualbf_dir / "TCB.md").read_text(encoding="utf-8")

            # Missing ENV_REFERENCE.md fails alignment
            self.assertFalse(validate_docs.validate_env_docs_alignment(str(tmp_root)))

            # Syncing generates ENV_REFERENCE.md without touching README.md or TCB.md
            export_lean_specs.sync_env_docs(str(ualbf_dir))
            env_ref_path = ualbf_dir / "ENV_REFERENCE.md"
            self.assertTrue(env_ref_path.exists())
            self.assertTrue(validate_docs.validate_env_docs_alignment(str(tmp_root)))
            self.assertEqual(
                (tmp_root / "README.md").read_text(encoding="utf-8"), readme_before
            )
            self.assertEqual(
                (ualbf_dir / "TCB.md").read_text(encoding="utf-8"), tcb_before
            )

            # Corrupt a default value inside ENV_REFERENCE.md
            corrupted = env_ref_path.read_text(encoding="utf-8").replace(
                "| `UALBF_TARGET_MIN_LOG10` | integer | `37` |",
                "| `UALBF_TARGET_MIN_LOG10` | integer | `35` |",
            )
            env_ref_path.write_text(corrupted, encoding="utf-8")
            self.assertFalse(validate_docs.validate_env_docs_alignment(str(tmp_root)))

            # Remove an active variable row from ENV_REFERENCE.md
            missing_var = "\n".join(
                line
                for line in env_ref_path.read_text(encoding="utf-8").splitlines()
                if "UALBF_TARGET_MIN_LOG10" not in line
            )
            env_ref_path.write_text(missing_var + "\n", encoding="utf-8")
            self.assertFalse(validate_docs.validate_env_docs_alignment(str(tmp_root)))

            # Re-syncing restores alignment
            export_lean_specs.sync_env_docs(str(ualbf_dir))
            self.assertTrue(validate_docs.validate_env_docs_alignment(str(tmp_root)))

    def test_staging_workspace_copies_top_level_manifests(self):
        temp_dir = tempfile.mkdtemp(prefix="test_staging_")
        try:
            auditor._setup_staging_workspace(self.repo_root, temp_dir)
            for manifest_name in (
                "env_manifest.json",
                "env_manifest.schema.json",
                "docs_manifest.json",
                "README.md",
            ):
                target = os.path.join(temp_dir, manifest_name)
                self.assertTrue(
                    os.path.exists(target),
                    f"{manifest_name} should exist in staging workspace",
                )
                self.assertFalse(
                    os.path.islink(target) and not os.path.exists(target),
                    f"{manifest_name} should not be a broken symlink",
                )

            old_cwd = os.getcwd()
            try:
                os.chdir(temp_dir)
                with mock.patch.dict(os.environ, {"UALBF_IN_STAGING_WORKSPACE": "1"}):
                    manifest, schema = env_util.load_manifest_and_schema()
                    self.assertIsInstance(manifest, dict)
                    self.assertTrue(validate_docs.validate_env_manifest(temp_dir))
            finally:
                os.chdir(old_cwd)
        finally:
            shutil.rmtree(temp_dir, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
