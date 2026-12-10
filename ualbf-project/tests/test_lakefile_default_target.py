"""Regression tests ensuring lean_lib UALBF is the default Lake build target."""

from __future__ import annotations

import re
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
MONOREPO_ROOT = PROJECT_ROOT.parent
LAKEFILE_PATH = PROJECT_ROOT / "lean4-proofs" / "lakefile.lean"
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
    """Bare `lake build` must compile lean_lib UALBF by default."""
    content = LAKEFILE_PATH.read_text(encoding="utf-8")
    assert _has_default_target_attribute(content, "lean_lib", "UALBF"), (
        "ualbf-project/lean4-proofs/lakefile.lean must annotate "
        "`lean_lib UALBF` with `@[default_target]` so bare `lake build` "
        "compiles the proof library instead of exiting as a no-op."
    )


def test_validator_exe_is_not_default_target() -> None:
    """`lean_exe validator` must remain explicit so bare `lake build` does not need -lverification_lib."""
    content = LAKEFILE_PATH.read_text(encoding="utf-8")
    assert not _has_default_target_attribute(content, "lean_exe", "validator"), (
        "ualbf-project/lean4-proofs/lakefile.lean must not annotate "
        "`lean_exe validator` with `@[default_target]`."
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
    """ci.yml should invoke `lake build -Kwarnings_as_errors UALBF UALBF:static` without a trailing bare build."""
    content = CI_WORKFLOW_PATH.read_text(encoding="utf-8")
    assert "lake build -Kwarnings_as_errors UALBF UALBF:static" in content
    assert (
        re.search(r"^\s*lake build -Kwarnings_as_errors\s*$", content, re.MULTILINE)
        is None
    ), (
        "ci.yml should not contain a redundant bare `lake build -Kwarnings_as_errors` line."
    )
