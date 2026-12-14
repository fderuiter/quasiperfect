"""Regression tests ensuring root lakefile.toml defaultTargets build core libraries and not validator."""

from __future__ import annotations

import re
import tomllib
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
MONOREPO_ROOT = PROJECT_ROOT.parent
LAKEFILE_PATH = MONOREPO_ROOT / "lakefile.toml"
CI_WORKFLOW_PATH = MONOREPO_ROOT / ".github" / "workflows" / "ci.yml"


def _has_default_target_attribute(
    lakefile_text: str, decl_kind: str, target_name: str
) -> bool:
    """Return True if `<decl_kind> <target_name>` directly carries `@[default_target]`."""
    pattern = re.compile(
        rf"@\[[^\]]*\bdefault_target\b[^\]]*\](?:\s|--[^\n]*\n)*"
        rf"{re.escape(decl_kind)}\s+«?{re.escape(target_name)}»?\b",
        re.MULTILINE,
    )
    return pattern.search(lakefile_text) is not None


def test_ualbf_library_has_default_target_attribute() -> None:
    """Bare `lake build` must compile core proof libraries by default."""
    config = tomllib.loads(LAKEFILE_PATH.read_text(encoding="utf-8"))
    default_targets = config.get("defaultTargets", [])
    for lib in ("NumberTheory", "Quasiperfect", "Search"):
        assert lib in default_targets, (
            f"lakefile.toml defaultTargets must include `{lib}` so bare `lake build` "
            "compiles the core proof libraries instead of exiting as a no-op."
        )


def test_validator_exe_is_not_default_target() -> None:
    """`validator` must remain explicit so bare `lake build` does not need -lverification_lib."""
    config = tomllib.loads(LAKEFILE_PATH.read_text(encoding="utf-8"))
    default_targets = config.get("defaultTargets", [])
    assert "validator" not in default_targets, (
        "lakefile.toml defaultTargets must not include `validator`."
    )


def test_default_target_detector_rejects_missing_or_misplaced_attribute() -> None:
    """Verify the detector fails when `@[default_target]` is removed or attached elsewhere."""
    without_attr = """
lean_lib UALBF where
  moreLinkObjs := #[libleanffi]

lean_exe validator where
  root := `Validator
"""
    assert not _has_default_target_attribute(without_attr, "lean_lib", "UALBF")

    on_validator_only = """
lean_lib UALBF where
  moreLinkObjs := #[libleanffi]

@[default_target]
lean_exe validator where
  root := `Validator
"""
    assert not _has_default_target_attribute(on_validator_only, "lean_lib", "UALBF")
    assert _has_default_target_attribute(on_validator_only, "lean_exe", "validator")


def test_ci_lean_job_has_no_redundant_bare_lake_build() -> None:
    """ci.yml should invoke explicit root lake build targets without a trailing bare build."""
    content = CI_WORKFLOW_PATH.read_text(encoding="utf-8")
    assert "lake build NumberTheory Quasiperfect Search" in content
    assert "lake build QuasiperfectCerts.Bound10Cert" in content
    assert "lake build export-manifest" in content
    assert re.search(r"^\s*lake build\s*$", content, re.MULTILINE) is None, (
        "ci.yml should not contain a redundant bare `lake build` line."
    )
