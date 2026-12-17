"""
Unit Test Suite for Centralized Build Environment Manifest and Validation
==========================================================================

Verifies:
1. Schema validation of env_manifest.json against env_manifest.schema.json.
2. Presence of active Lean, Makefile, Astro site, and certificate keys and
   absence of retired Rust/cluster keys.
3. Runtime typed environment variable accessors (get_env_var, require_env_var).
4. Immediate execution halt when deprecated bypass flags are present in os.environ.
5. Exact synchronization between env_manifest.json and ualbf-project/ENV_REFERENCE.md.
"""

import os
import unittest
from pathlib import Path
from unittest import mock

import env_util
import manifest_util

EXPECTED_ACTIVE_KEYS = frozenset(
    {
        "ASTRO_BASE",
        "LEAN_SYSROOT",
        "REF_PROOF_TREE_BOUND",
        "REF_PROOF_TREE_OUT",
        "SITE_DIST_DIR",
        "SKIP_LEAN_CACHE",
        "SKIP_LEAN_FMT",
        "SKIP_LITERALS_CHECK",
        "SKIP_STATIC_LINTERS",
        "UALBF_BOUNDS_MANIFEST_PATH",
        "UALBF_CERT_PATH",
        "UALBF_LEAN_PROOFS_DIR",
        "UALBF_MANIFEST_PATH",
        "UALBF_MAX_CERT_SIZE_MB",
        "UALBF_PROOF_MANIFEST",
        "UALBF_PROOF_MANIFEST_PATH",
        "UALBF_TRUSTED_PUBLIC_KEY",
    }
)

EXPECTED_DEPRECATED_KEYS = frozenset(
    {
        "ALLOW_UNVERIFIED_BUILD",
        "UALBF_DUMMY_PAPER_CI",
        "UALBF_SKIP_VALIDATION",
    }
)

RETIRED_KEYS = frozenset(
    {
        "MOCK_LEAN",
        "UALBF_ALLOW_UNVERIFIED_GPU",
        "UALBF_CLUSTER_TOKEN",
        "UALBF_ENABLE_DIAGNOSTICS",
        "UALBF_FP_RATE",
        "UALBF_MODE",
        "UALBF_SIEVE_LIMIT",
        "UALBF_TARGET_MAX_LOG10",
        "UALBF_TARGET_MIN_LOG10",
        "UALBF_THREADS",
        "UALBF_VALIDATOR_BIN",
    }
)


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
        self.assertIsInstance(schema, dict)

        active_keys = {k for k, v in manifest.items() if v["status"] == "active"}
        deprecated_keys = {
            k for k, v in manifest.items() if v["status"] == "deprecated"
        }
        self.assertEqual(active_keys, EXPECTED_ACTIVE_KEYS)
        self.assertEqual(deprecated_keys, EXPECTED_DEPRECATED_KEYS)
        self.assertTrue(RETIRED_KEYS.isdisjoint(manifest.keys()))

    def test_env_reference_matches_rendered_manifest(self):
        manifest_path = os.path.join(self.repo_root, "env_manifest.json")
        schema_path = os.path.join(self.repo_root, "env_manifest.schema.json")
        manifest, _ = env_util.load_manifest_and_schema(manifest_path, schema_path)

        env_ref_path = Path(self.repo_root) / "ualbf-project" / "ENV_REFERENCE.md"
        actual = env_ref_path.read_text(encoding="utf-8")
        expected = manifest_util.render_env_reference(manifest)
        self.assertEqual(actual, expected)
        self.assertIn("make sync-env-reference", actual)
        self.assertNotIn("make verify-sync", actual)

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
            self.assertEqual(env_util.get_env_var("REF_PROOF_TREE_BOUND"), 1000000)
            self.assertEqual(env_util.get_env_var("ASTRO_BASE"), "/quasiperfect")
            self.assertEqual(env_util.get_env_var("SITE_DIST_DIR"), "site/dist")
            self.assertFalse(env_util.get_env_var("SKIP_LEAN_CACHE"))
            self.assertFalse(env_util.get_env_var("SKIP_LEAN_FMT"))
            self.assertFalse(env_util.get_env_var("SKIP_LITERALS_CHECK"))
            self.assertFalse(env_util.get_env_var("SKIP_STATIC_LINTERS"))
            self.assertIsNone(env_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY"))
            self.assertIsNone(env_util.get_env_var("UALBF_LEAN_PROOFS_DIR"))

        with mock.patch.dict(
            os.environ,
            {
                "UALBF_MAX_CERT_SIZE_MB": "25.5",
                "REF_PROOF_TREE_BOUND": "500000",
                "SKIP_LEAN_CACHE": "1",
                "ASTRO_BASE": "/custom-base",
                "UALBF_TRUSTED_PUBLIC_KEY": "1234567890abcdef",
            },
            clear=True,
        ):
            self.assertEqual(env_util.get_env_var("UALBF_MAX_CERT_SIZE_MB"), 25.5)
            self.assertEqual(env_util.get_env_var("REF_PROOF_TREE_BOUND"), 500000)
            self.assertTrue(env_util.get_env_var("SKIP_LEAN_CACHE"))
            self.assertEqual(env_util.get_env_var("ASTRO_BASE"), "/custom-base")
            self.assertEqual(
                env_util.get_env_var("UALBF_TRUSTED_PUBLIC_KEY"), "1234567890abcdef"
            )

        with (
            mock.patch.dict(
                os.environ, {"REF_PROOF_TREE_BOUND": "invalid"}, clear=True
            ),
            self.assertRaises(ValueError),
        ):
            env_util.get_env_var("REF_PROOF_TREE_BOUND")

        with (
            mock.patch.dict(os.environ, {"SKIP_LEAN_CACHE": "maybe"}, clear=True),
            self.assertRaises(ValueError),
        ):
            env_util.get_env_var("SKIP_LEAN_CACHE")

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
