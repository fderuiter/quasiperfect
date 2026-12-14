"""
Unit Test Suite for Centralized Build Environment Manifest and Validation
==========================================================================

Verifies:
1. Schema validation of env_manifest.json against env_manifest.schema.json.
2. Runtime typed environment variable accessors (get_env_var, require_env_var).
3. Immediate execution halt when deprecated bypass flags are present in os.environ.
"""

import os
import unittest
from unittest import mock

import env_util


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
            self.assertEqual(env_util.get_env_var("UALBF_MAX_CERT_SIZE_MB"), 10.0)
            self.assertEqual(env_util.get_env_var("UALBF_SIEVE_LIMIT"), 0)
            self.assertEqual(env_util.get_env_var("UALBF_TARGET_MIN_LOG10"), 37)
            self.assertEqual(env_util.get_env_var("UALBF_TARGET_MAX_LOG10"), 46)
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

        with (
            mock.patch.dict(os.environ, {"UALBF_THREADS": "invalid"}, clear=True),
            self.assertRaises(ValueError),
        ):
            env_util.get_env_var("UALBF_THREADS")

    def test_require_env_var(self):
        with mock.patch.dict(
            os.environ, {"UALBF_TRUSTED_PUBLIC_KEY": "abcd"}, clear=True
        ):
            val = env_util.require_env_var("UALBF_TRUSTED_PUBLIC_KEY")
            self.assertEqual(val, "abcd")

        with (
            mock.patch.dict(os.environ, {}, clear=True),
            self.assertRaises(ValueError),
        ):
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


if __name__ == "__main__":
    unittest.main()
