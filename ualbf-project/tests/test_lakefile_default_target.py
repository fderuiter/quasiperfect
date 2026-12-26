"""Regression tests ensuring root lakefile.toml defaultTargets build core libraries and not validator."""

from __future__ import annotations

import re
import tomllib
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
MONOREPO_ROOT = PROJECT_ROOT.parent
LAKEFILE_PATH = MONOREPO_ROOT / "lakefile.toml"
CI_WORKFLOW_PATH = MONOREPO_ROOT / ".github" / "workflows" / "ci.yml"
MAKEFILE_PATH = PROJECT_ROOT / "Makefile"
SEARCH_ROOT_PATH = MONOREPO_ROOT / "Search.lean"


def _declared_lean_executables() -> list[dict[str, str]]:
    """Return every `[[lean_exe]]` table declared in `lakefile.toml`."""
    config = tomllib.loads(LAKEFILE_PATH.read_text(encoding="utf-8"))
    raw_exes = config.get("lean_exe", [])
    assert isinstance(raw_exes, list) and raw_exes, (
        "lakefile.toml must declare at least one [[lean_exe]] target."
    )
    executables: list[dict[str, str]] = []
    for entry in raw_exes:
        assert isinstance(entry, dict), f"Invalid [[lean_exe]] entry: {entry!r}"
        name = entry.get("name")
        root = entry.get("root")
        assert isinstance(name, str) and name, f"Missing [[lean_exe]] name: {entry!r}"
        assert isinstance(root, str) and root, f"Missing [[lean_exe]] root: {entry!r}"
        executables.append({"name": name, "root": root})
    return executables


def _extract_ci_lean_job(ci_text: str) -> str:
    """Return the combined `lean-core:` and `lean-certs:` job blocks from `.github/workflows/ci.yml`."""
    blocks: list[str] = []
    for job_name in ("lean-core", "lean-certs"):
        match = re.search(
            rf"^  {re.escape(job_name)}:\n(.*?)(?=^  [A-Za-z0-9_-]+:\n|\Z)",
            ci_text,
            re.MULTILINE | re.DOTALL,
        )
        assert match is not None, (
            f"Could not locate `{job_name}:` job in .github/workflows/ci.yml."
        )
        blocks.append(match.group(0))
    return "\n".join(blocks)


def _extract_makefile_target_block(makefile_text: str, target: str) -> str:
    """Return the recipe lines for a Makefile target."""
    match = re.search(
        rf"^{re.escape(target)}:[^\n]*\n(.*?)(?=^[A-Za-z0-9_.-]+:|\Z)",
        makefile_text,
        re.MULTILINE | re.DOTALL,
    )
    assert match is not None, f"Could not locate `{target}:` target in {MAKEFILE_PATH}."
    return match.group(1)


def _extract_lake_build_targets(text: str) -> set[str]:
    """Collect all explicit target names passed to `lake build ...` commands."""
    targets: set[str] = set()
    for match in re.finditer(r"\blake\s+build\s+([^\n&#;|]+)", text):
        for token in match.group(1).split():
            if not token.startswith("-"):
                targets.add(token)
    return targets


def _extract_lake_exe_invocations(text: str) -> set[str]:
    """Collect all executable names invoked via `lake exe <name>`."""
    return set(re.findall(r"\blake\s+exe\s+([A-Za-z0-9_-]+)", text))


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
    for lib in ("NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"):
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
    assert "lake build QuasiperfectCerts" in content
    assert "lake build export-manifest" in content
    assert re.search(r"^\s*lake build\s*$", content, re.MULTILINE) is None, (
        "ci.yml should not contain a redundant bare `lake build` line."
    )


def test_ci_and_makefile_build_all_declared_lean_executables() -> None:
    """Every `[[lean_exe]]` in `lakefile.toml` must be built in ci.yml and Makefile."""
    executables = _declared_lean_executables()
    ci_lean_job = _extract_ci_lean_job(CI_WORKFLOW_PATH.read_text(encoding="utf-8"))
    ci_built = _extract_lake_build_targets(ci_lean_job)

    makefile_lean_block = _extract_makefile_target_block(
        MAKEFILE_PATH.read_text(encoding="utf-8"), "lean"
    )
    makefile_built = _extract_lake_build_targets(makefile_lean_block)

    for exe in executables:
        exe_name = exe["name"]
        root_parts = exe["root"].split(".")
        root_file = MONOREPO_ROOT.joinpath(*root_parts[:-1], f"{root_parts[-1]}.lean")
        assert root_file.is_file(), (
            f"Declared [[lean_exe]] `{exe_name}` root module missing: {root_file}"
        )
        assert exe_name in ci_built, (
            f"ci.yml `lean` job must build declared [[lean_exe]] `{exe_name}` "
            f"(built targets: {sorted(ci_built)})."
        )
        assert exe_name in makefile_built, (
            f"ualbf-project/Makefile `lean` target must build declared [[lean_exe]] "
            f"`{exe_name}` (built targets: {sorted(makefile_built)})."
        )

    build_pos = makefile_lean_block.find("lake build ")
    export_pos = makefile_lean_block.find("lake exe export-manifest")
    assert 0 <= build_pos < export_pos, (
        "ualbf-project/Makefile `lean` target must run `lake build` before "
        "`lake exe export-manifest`."
    )


def test_ci_lean_job_invokes_all_declared_lean_executables() -> None:
    """ci.yml `lean` job must invoke every `[[lean_exe]]` declared in `lakefile.toml`."""
    executables = _declared_lean_executables()
    ci_lean_job = _extract_ci_lean_job(CI_WORKFLOW_PATH.read_text(encoding="utf-8"))
    ci_invoked = _extract_lake_exe_invocations(ci_lean_job)

    for exe in executables:
        exe_name = exe["name"]
        assert exe_name in ci_invoked, (
            f"ci.yml `lean` job must invoke declared [[lean_exe]] `{exe_name}` "
            f"via `lake exe {exe_name}` (invoked: {sorted(ci_invoked)})."
        )


def test_search_library_imports_no_top_level_main() -> None:
    """`Search.lean` must not import any module defining top-level `def main`."""
    search_text = SEARCH_ROOT_PATH.read_text(encoding="utf-8")
    imported_modules = re.findall(
        r"^\s*import\s+([A-Za-z0-9_.]+)", search_text, re.MULTILINE
    )
    assert imported_modules, "Search.lean must import at least one Search module."

    top_level_main_re = re.compile(
        r"^(?:private\s+|protected\s+)?def\s+(?:_root_\.)?main\b", re.MULTILINE
    )
    for mod in imported_modules:
        parts = mod.split(".")
        mod_path = MONOREPO_ROOT.joinpath(*parts[:-1], f"{parts[-1]}.lean")
        assert mod_path.is_file(), f"Imported module file not found: {mod_path}"
        mod_text = mod_path.read_text(encoding="utf-8")
        assert top_level_main_re.search(mod_text) is None, (
            f"Module `{mod}` ({mod_path}) imported by Search.lean defines a top-level "
            "`def main`; extract CLI entrypoints into a dedicated `*Main.lean` module."
        )
