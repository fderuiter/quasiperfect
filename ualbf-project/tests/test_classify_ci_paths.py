"""Unit and repository-wide tests for declarative CI path classification."""

from __future__ import annotations

import io
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

import classify_ci_paths

REPO_ROOT = Path(__file__).resolve().parents[2]
UALBF_ROOT = REPO_ROOT / "ualbf-project"

FULL = classify_ci_paths.FULL_FLAGS
NONE = classify_ci_paths.NONE_FLAGS
FRONTEND_AND_PAPER = classify_ci_paths.FRONTEND_AND_PAPER_FLAGS
FRONTEND_ONLY = classify_ci_paths.FRONTEND_ONLY_FLAGS
FRONTEND_STATIC_ONLY = classify_ci_paths.FRONTEND_STATIC_ONLY_FLAGS
CORE_PYTHON_PAPER_FRONTEND_STATIC = (
    classify_ci_paths.CORE_PYTHON_PAPER_FRONTEND_STATIC_FLAGS
)
LEAN_CERTS_PYTHON_PAPER_FRONTEND_STATIC = (
    classify_ci_paths.LEAN_CERTS_PYTHON_PAPER_FRONTEND_STATIC_FLAGS
)
CORE_PYTHON_PAPER = classify_ci_paths.CORE_PYTHON_PAPER_FLAGS
CORE_PYTHON = classify_ci_paths.CORE_PYTHON_FLAGS
PAPER_PYTHON = classify_ci_paths.PAPER_PYTHON_FLAGS
PYTHON_ONLY = classify_ci_paths.PYTHON_ONLY_FLAGS


def _git_ls_files() -> list[str]:
    output = subprocess.check_output(
        ["git", "ls-files"],
        cwd=REPO_ROOT,
        text=True,
    )
    return [
        line.strip()
        for line in output.splitlines()
        if line.strip() and (REPO_ROOT / line.strip()).exists()
    ]


def _tracked_files_under(rel_dir: str) -> list[str]:
    prefix = rel_dir if rel_dir.endswith("/") else f"{rel_dir}/"
    files = [path for path in _git_ls_files() if path.startswith(prefix)]
    assert files, f"Expected tracked files under {prefix}"
    return files


def test_shared_full_pipeline_paths() -> None:
    expected_full_paths = [
        ".github/workflows/ci.yml",
        ".github/actions/setup-python/action.yml",
        ".github/actions/setup-custom/action.yml",
        ".github/actions/setup-lean/action.yml",
        ".github/actions/setup-node/action.yml",
        ".github/actions/populate-lean-objects/action.yml",
        "ualbf-project/Makefile",
        "ualbf-project/scripts/classify_ci_paths.py",
        "ualbf-project/manifest_util.py",
    ]
    for path in expected_full_paths:
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "shared_full_pipeline", path
        assert match.flags == FULL, path

    for path in ("manifest.json",):
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "lean_shared_and_root", path
        assert match.flags == CORE_PYTHON_PAPER_FRONTEND_STATIC, path
        assert match.flags.lean_core is True
        assert match.flags.lean_certs is True
        assert match.flags.frontend_lint is False
        assert match.flags.frontend_static is True
        assert match.flags.frontend_full is False


def test_every_script_in_ualbf_scripts_routes_to_exact_required_flags() -> None:
    expected_by_script = {
        "ualbf-project/scripts/classify_ci_paths.py": FULL,
        "ualbf-project/scripts/check_coverage_gates.py": CORE_PYTHON,
        "ualbf-project/scripts/check-code-quality.sh": CORE_PYTHON,
        "ualbf-project/scripts/check_lean_fmt.sh": CORE_PYTHON,
        "ualbf-project/scripts/fetch_proofwidgets_assets.sh": CORE_PYTHON,
        "ualbf-project/scripts/verify_paper_sync.py": PAPER_PYTHON,
        "ualbf-project/scripts/validate_paper.py": PAPER_PYTHON,
        "ualbf-project/scripts/parse_latex_log.py": PAPER_PYTHON,
        "ualbf-project/scripts/auto_merge_policy.py": PYTHON_ONLY,
        "ualbf-project/scripts/check_action_pins.py": PYTHON_ONLY,
        "ualbf-project/scripts/check_python_quality.py": PYTHON_ONLY,
        "ualbf-project/scripts/check_readme_humanization.py": PYTHON_ONLY,
        "ualbf-project/scripts/sync_env_reference.py": PYTHON_ONLY,
        "ualbf-project/scripts/sync_readme_bounds.py": PYTHON_ONLY,
    }

    on_disk_scripts = sorted(
        path.relative_to(REPO_ROOT).as_posix()
        for path in (UALBF_ROOT / "scripts").iterdir()
        if path.is_file()
    )
    assert set(on_disk_scripts) == set(expected_by_script), (
        "Update expected_by_script when adding or removing scripts under ualbf-project/scripts/"
    )

    for script_path, expected_flags in expected_by_script.items():
        match = classify_ci_paths.classify_path(script_path)
        assert match.flags == expected_flags, (
            f"{script_path}: expected {expected_flags}, got {match.flags} (rule={match.rule_name})"
        )


def test_every_package_and_paper_file_routes_to_exact_required_flags() -> None:
    expected_by_dir = {
        "ualbf-project/paper/": PAPER_PYTHON,
    }
    for rel_dir, expected_flags in expected_by_dir.items():
        for tracked_path in _tracked_files_under(rel_dir):
            match = classify_ci_paths.classify_path(tracked_path)
            assert match.flags == expected_flags, (
                f"{tracked_path}: expected {expected_flags}, got {match.flags} (rule={match.rule_name})"
            )

    for path in (
        "ualbf-project/cert_util.py",
        "ualbf-project/cli_util.py",
        "ualbf-project/env_util.py",
        "ualbf-project/hash_util.py",
        "ualbf-project/time_utils.py",
    ):
        assert classify_ci_paths.classify_path(path).flags == CORE_PYTHON_PAPER, path


def test_lean_and_core_config_paths_trigger_expected_ci_flags() -> None:
    match = classify_ci_paths.classify_path("ualbf-project/coverage_ratchet.json")
    assert match.flags == CORE_PYTHON_PAPER
    assert match.flags.paper is True
    assert match.flags.frontend_static is False
    assert match.flags.frontend_full is False

    for path in (
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "NumberTheory.lean",
        "Quasiperfect.lean",
    ):
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "lean_shared_and_root", path
        assert match.flags == CORE_PYTHON_PAPER_FRONTEND_STATIC, path
        assert match.flags.lean_core is True
        assert match.flags.lean_certs is True

    for rel_dir in ("NumberTheory/", "Quasiperfect/"):
        for tracked_path in _tracked_files_under(rel_dir):
            match = classify_ci_paths.classify_path(tracked_path)
            assert match.flags == CORE_PYTHON_PAPER_FRONTEND_STATIC, (
                f"{tracked_path}: expected {CORE_PYTHON_PAPER_FRONTEND_STATIC}, got {match.flags}"
            )
            assert match.flags.lean_core is True
            assert match.flags.lean_certs is True
            assert match.flags.paper is True
            assert match.flags.frontend_lint is False
            assert match.flags.frontend_static is True
            assert match.flags.frontend_full is False

    for path in ("QuasiperfectCerts.lean", *_tracked_files_under("QuasiperfectCerts/")):
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "lean_certs_only", path
        assert match.flags == LEAN_CERTS_PYTHON_PAPER_FRONTEND_STATIC, path
        assert match.flags.core is True
        assert match.flags.lean_core is False
        assert match.flags.lean_certs is True
        assert match.flags.paper is True
        assert match.flags.frontend_lint is False
        assert match.flags.frontend_static is True
        assert match.flags.frontend_full is False

    tracked_search = _tracked_files_under("Search/")
    exporter_paths = [
        path
        for path in tracked_search
        if path == "Search/ExportManifest.lean"
        or path.startswith("Search/ExportManifest/")
    ]
    non_exporter_search_paths = [
        "Search.lean",
        *[path for path in tracked_search if path not in exporter_paths],
    ]
    assert exporter_paths, "Expected tracked Search/ExportManifest* files"
    assert len(non_exporter_search_paths) > 1, (
        "Expected tracked non-exporter Search/ files"
    )

    for path in exporter_paths:
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "lean_manifest_exporter", path
        assert match.flags == CORE_PYTHON_PAPER_FRONTEND_STATIC, path
        assert match.flags.core is True
        assert match.flags.lean_core is True
        assert match.flags.lean_certs is True
        assert match.flags.python is True
        assert match.flags.paper is True
        assert match.flags.frontend_lint is False
        assert match.flags.frontend_static is True
        assert match.flags.frontend_full is False

    for path in non_exporter_search_paths:
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "lean_core_only", path
        assert match.flags == CORE_PYTHON, path
        assert match.flags.core is True
        assert match.flags.lean_core is True
        assert match.flags.lean_certs is False
        assert match.flags.python is True
        assert match.flags.paper is False
        assert match.flags.frontend_lint is False
        assert match.flags.frontend_static is False
        assert match.flags.frontend_full is False


def test_frontend_paths_route_to_frontend_only() -> None:
    for path in (
        "site/src/lib/manifests.ts",
        "site/src/styles/global.css",
        "site/scripts/check-site.mjs",
        "site/package-lock.json",
        "site-audit/package.json",
        ".lighthouserc.json",
    ):
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "frontend_only", path
        assert match.flags == FRONTEND_ONLY, path
        assert match.flags.paper is False, path
        result = classify_ci_paths.classify_paths([path])
        assert result.flags == FRONTEND_ONLY, path


def test_shared_results_narrative_paths_route_to_frontend_and_paper() -> None:
    rule_names = [rule.name for rule in classify_ci_paths.ROUTING_RULES]
    assert rule_names.index("shared_results_narrative") < rule_names.index(
        "frontend_only"
    )

    narrative_paths = [
        *_tracked_files_under("site/src/data/results/"),
        "site/scripts/export-results-latex.mjs",
        "site/scripts/checks/results-narrative.mjs",
        "site/scripts/test-results-narrative.mjs",
    ]
    for path in narrative_paths:
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "shared_results_narrative", path
        assert match.flags == FRONTEND_AND_PAPER, path
        assert match.flags.paper is True, path
        assert match.flags.frontend_lint is True, path
        assert match.flags.frontend_static is True, path
        assert match.flags.frontend_full is True, path
        assert match.flags.core is False, path
        assert match.flags.lean_core is False, path
        assert match.flags.lean_certs is False, path
        assert match.flags.python is False, path

        result = classify_ci_paths.classify_paths([path])
        assert result.to_github_outputs() == {
            "core": "false",
            "lean_core": "false",
            "lean_certs": "false",
            "python": "false",
            "paper": "true",
            "frontend_lint": "true",
            "frontend_static": "true",
            "frontend_full": "true",
        }, path


def test_capture_readme_assets_routes_to_frontend_static_only() -> None:
    match = classify_ci_paths.classify_path("scripts/capture-readme-assets.ts")
    assert match.rule_name == "frontend_static_only"
    assert match.flags == FRONTEND_STATIC_ONLY
    assert match.flags.frontend_lint is True
    assert match.flags.frontend_static is True
    assert match.flags.frontend_full is False
    assert match.flags.core is False
    assert match.flags.lean_core is False
    assert match.flags.lean_certs is False
    assert match.flags.python is False
    assert match.flags.paper is False

    result = classify_ci_paths.classify_paths(["scripts/capture-readme-assets.ts"])
    assert result.to_github_outputs() == {
        "core": "false",
        "lean_core": "false",
        "lean_certs": "false",
        "python": "false",
        "paper": "false",
        "frontend_lint": "true",
        "frontend_static": "true",
        "frontend_full": "false",
    }


def test_editor_config_docs_and_doc_allowlist_routing() -> None:
    static_only_paths = [
        ".devcontainer/devcontainer.json",
        ".devcontainer/post-create.sh",
        ".vscode/settings.json",
        ".vscode/extensions.json",
        ".vscode/tasks.json",
        "ualbf.code-workspace",
        "ualbf-project/.gitignore",
        ".gitignore",
        ".gitattributes",
        ".github/CODEOWNERS",
        ".yamllint.yml",
        ".github/tools/markdownlint/package.json",
        ".github/tools/markdownlint/package-lock.json",
        "README.md",
        "ualbf-project/TODO.md",
        "ualbf-project/TCB.md",
        "ualbf-project/ENV_REFERENCE.md",
        ".jules/skills/tdd/SKILL.md",
        "ualbf-project/prototypes/experiment.py",
    ]
    for path in static_only_paths:
        result = classify_ci_paths.classify_paths([path])
        assert result.flags == NONE, f"{path}: got {result.flags}"


def test_dependabot_and_pre_commit_configs_route_to_python_only() -> None:
    for path in (".github/dependabot.yml", ".pre-commit-config.yaml"):
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "python_only", path
        assert match.flags == PYTHON_ONLY, f"{path}: got {match.flags}"

        result = classify_ci_paths.classify_paths([path])
        assert result.flags == PYTHON_ONLY, f"{path}: got {result.flags}"
        assert result.matched_rules == ("python_only",), path
        assert result.fail_closed_reason is None, path


def test_agents_md_and_markdownlint_config_route_to_python_only() -> None:
    for path in ("AGENTS.md", ".markdownlint.json"):
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "python_only", path
        assert match.flags == PYTHON_ONLY, f"{path}: got {match.flags}"
        assert match.flags.python is True, path
        assert match.flags.core is False, path
        assert match.flags.paper is False, path
        assert match.flags.frontend_static is False, path
        assert match.flags.frontend_full is False, path

        result = classify_ci_paths.classify_paths([path])
        assert result.flags == PYTHON_ONLY, f"{path}: got {result.flags}"
        assert result.matched_rules == ("python_only",), path
        assert result.fail_closed_reason is None, path


@pytest.mark.parametrize(
    "bad_paths",
    [
        [],
        ["", "   ", "\n"],
        ["../outside.py"],
        ["ualbf-project/../flake.nix"],
        ["/etc/passwd"],
        ["ualbf-project\\auditor.py"],
        ["ualbf-project/auditor.py\x00"],
        ["ualbf-project/scripts/"],
        ["brand-new-top-level/file.txt"],
        ["ualbf-project/scripts/unrecognized_new_script.py"],
        ["README.md", "brand-new-top-level/file.txt"],
        ["README.md", "../traversal.md"],
    ],
)
def test_fail_closed_on_empty_invalid_traversal_or_unrecognized_paths(
    bad_paths: list[str],
) -> None:
    result = classify_ci_paths.classify_paths(bad_paths)
    assert result.flags == FULL
    assert result.fail_closed_reason is not None


def test_replay_audit_commits() -> None:
    """Replay representative commits verifying zero gate bypasses and zero frontend over-triggers."""
    # Core Python modules + cert_util.py + tests
    commit_core_py = [
        "pyproject.toml",
        "ualbf-project/cert_util.py",
        "ualbf-project/cli_util.py",
        "ualbf-project/time_utils.py",
        "ualbf-project/tests/test_python_lint_config.py",
        "ualbf-project/tests/test_cli_error_handling.py",
    ]
    res_core_py = classify_ci_paths.classify_paths(commit_core_py)
    assert res_core_py.flags == CORE_PYTHON_PAPER
    assert res_core_py.fallback_paths == ()

    # 26c143f (PR #813): editor/devcontainer/README only
    commit_26c143f = [
        ".devcontainer/devcontainer.json",
        ".devcontainer/post-create.sh",
        "README.md",
        "ualbf.code-workspace",
    ]
    res_26c143f = classify_ci_paths.classify_paths(commit_26c143f)
    assert res_26c143f.flags == NONE
    assert res_26c143f.fallback_paths == ()


def test_all_tracked_files_map_to_explicit_rules_with_no_shadowed_rules() -> None:
    """Verify every tracked file in git ls-files hits an explicit rule and zero rules are shadowed."""
    tracked_files = _git_ls_files()
    assert tracked_files

    unmatched: list[str] = []
    for tracked_path in tracked_files:
        match = classify_ci_paths.classify_path(tracked_path)
        if match.rule_name.startswith("fail_closed_"):
            unmatched.append(tracked_path)
    assert not unmatched, (
        f"Tracked files fell through to fail-closed fallback instead of an explicit rule: {unmatched}"
    )

    # Verify every single selector in ROUTING_RULES is reachable (never shadowed by an earlier rule)
    seen_names: set[str] = set()
    for rule in classify_ci_paths.ROUTING_RULES:
        assert rule.name not in seen_names, f"Duplicate rule name: {rule.name}"
        seen_names.add(rule.name)

        for exact_path in sorted(rule.exact):
            assert classify_ci_paths.normalize_repo_path(exact_path) == exact_path, (
                f"Non-normalized exact rule path in {rule.name}: {exact_path}"
            )
            match = classify_ci_paths.classify_path(exact_path)
            assert match.rule_name == rule.name, (
                f"Exact path '{exact_path}' in rule '{rule.name}' is shadowed by '{match.rule_name}'"
            )

        for prefix in rule.prefixes:
            assert prefix.endswith("/"), (
                f"Prefix '{prefix}' in rule '{rule.name}' must end with '/'"
            )
            sample = f"{prefix}__probe_file__.txt"
            match = classify_ci_paths.classify_path(sample)
            assert match.rule_name == rule.name, (
                f"Prefix '{prefix}' in rule '{rule.name}' is shadowed by '{match.rule_name}'"
            )

        for dir_prefix, suffix in rule.dir_suffixes:
            assert dir_prefix.endswith("/"), (
                f"dir_suffixes prefix '{dir_prefix}' in rule '{rule.name}' must end with '/'"
            )
            sample = f"{dir_prefix}__probe_file__{suffix}"
            match = classify_ci_paths.classify_path(sample)
            assert match.rule_name == rule.name, (
                f"Dir suffix '({dir_prefix}, {suffix})' in rule '{rule.name}' "
                f"is shadowed by '{match.rule_name}'"
            )
            # Ensure dir_suffixes does NOT cross directory boundaries
            nested_sample = f"{dir_prefix}nested/__probe_file__{suffix}"
            nested_match = classify_ci_paths.classify_path(nested_sample)
            assert nested_match.rule_name != rule.name, (
                f"Dir suffix '({dir_prefix}, {suffix})' in rule '{rule.name}' "
                "must not match nested subdirectories"
            )

        for suffix in rule.suffixes:
            sample = f"__probe_file__{suffix}"
            match = classify_ci_paths.classify_path(sample)
            assert match.rule_name == rule.name, (
                f"Suffix '{suffix}' in rule '{rule.name}' is shadowed by '{match.rule_name}'"
            )


def test_cli_writes_github_output_from_stdin_and_file(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    gh_out = tmp_path / "github_output.txt"
    monkeypatch.setattr(
        "sys.stdin",
        io.StringIO("ualbf-project/scripts/check_coverage_gates.py\n"),
    )
    rc = classify_ci_paths.main(["--github-output", str(gh_out)])
    assert rc == 0
    assert gh_out.read_text(encoding="utf-8") == (
        "core=true\nlean_core=true\nlean_certs=false\npython=true\n"
        "paper=false\nfrontend_lint=false\nfrontend_static=false\nfrontend_full=false\n"
    )

    # Reading from a file path with unrecognized path fails closed with warning
    files_txt = tmp_path / "pr_files.txt"
    files_txt.write_text("site/package-lock.json\nunknown/file.bin\n", encoding="utf-8")
    gh_out_2 = tmp_path / "github_output_2.txt"
    rc_2 = classify_ci_paths.main([str(files_txt), "--github-output", str(gh_out_2)])
    assert rc_2 == 0
    assert gh_out_2.read_text(encoding="utf-8") == (
        "core=true\nlean_core=true\nlean_certs=true\npython=true\n"
        "paper=true\nfrontend_lint=true\nfrontend_static=true\nfrontend_full=true\n"
    )

    # Missing file returns non-zero without writing github output
    gh_out_3 = tmp_path / "github_output_3.txt"
    rc_3 = classify_ci_paths.main(
        [str(tmp_path / "does_not_exist.txt"), "--github-output", str(gh_out_3)]
    )
    assert rc_3 == 1
    assert not gh_out_3.exists()


def test_docs_assets_png_only_routes_to_static_linters_only() -> None:
    """Automated Living README PNG-only refresh commits must skip Lean, paper, Python, and frontend builds."""
    png_refresh_files = [
        "docs/assets/site-overview-light.png",
        "docs/assets/site-overview-dark.png",
        "docs/assets/bento-proofs-light.png",
        "docs/assets/bento-proofs-dark.png",
        "docs/assets/bento-bounds-light.png",
        "docs/assets/bento-bounds-dark.png",
        "docs/assets/bento-explainer-light.png",
        "docs/assets/bento-explainer-dark.png",
        "docs/assets/social-preview.png",
    ]
    result = classify_ci_paths.classify_paths(png_refresh_files)
    assert result.flags == NONE
    assert result.matched_rules == ("static_linters_only",)
    assert result.fallback_paths == ()
    assert result.invalid_paths == ()
    assert result.fail_closed_reason is None

    # Mixing a PNG with a site or Lean file still enables the required heavy gates
    mixed_site = classify_ci_paths.classify_paths(
        ["docs/assets/site-overview-light.png", "site/src/pages/index.astro"]
    )
    assert mixed_site.flags == FRONTEND_ONLY

    mixed_lean = classify_ci_paths.classify_paths(
        ["docs/assets/social-preview.png", "NumberTheory/Basic.lean"]
    )
    assert mixed_lean.flags == CORE_PYTHON_PAPER_FRONTEND_STATIC


def _extract_detect_changes_script() -> str:
    """Extract and dedent the bash `run: |` script from ci.yml's detect-changes job."""
    ci_yml = (REPO_ROOT / ".github" / "workflows" / "ci.yml").read_text(
        encoding="utf-8"
    )
    detect_idx = ci_yml.index("\n  detect-changes:\n")
    lint_idx = ci_yml.index("\n  lint:\n")
    detect_block = ci_yml[detect_idx:lint_idx]
    match = re.search(r"        run: \|\n((?:          [^\n]*\n|\n)+)", detect_block)
    assert match is not None, "Expected `run: |` block inside detect-changes job"
    return textwrap.dedent(match.group(1))


def _parse_github_output(output_file: Path) -> dict[str, str]:
    parsed: dict[str, str] = {}
    for line in output_file.read_text(encoding="utf-8").splitlines():
        if "=" in line:
            key, val = line.split("=", 1)
            parsed[key] = val
    return parsed


def _init_temp_git_repo(tmp_path: Path) -> tuple[Path, str]:
    """Create a temporary git repo containing the real classify_ci_paths.py and manifest_util.py."""
    repo = tmp_path / "repo"
    scripts_dir = repo / "ualbf-project" / "scripts"
    scripts_dir.mkdir(parents=True)
    shutil.copy2(
        UALBF_ROOT / "manifest_util.py",
        repo / "ualbf-project" / "manifest_util.py",
    )
    shutil.copy2(
        UALBF_ROOT / "scripts" / "classify_ci_paths.py",
        scripts_dir / "classify_ci_paths.py",
    )
    assets_dir = repo / "docs" / "assets"
    assets_dir.mkdir(parents=True)
    (assets_dir / "site-overview-light.png").write_bytes(b"\x89PNG\r\n\x1a\nbase")

    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=repo, text=True).strip()

    git("init", "-b", "main")
    git("config", "user.name", "Test Bot")
    git("config", "user.email", "test@example.com")
    git("add", ".")
    git("commit", "-m", "initial")
    base_sha = git("rev-parse", "HEAD")
    return repo, base_sha


def test_detect_changes_push_classification_and_fail_closed_edge_cases(
    tmp_path: Path,
) -> None:
    """Verify ci.yml detect-changes classifies main pushes and fails closed on all unsafe edge cases."""
    script = _extract_detect_changes_script()
    repo, base_sha = _init_temp_git_repo(tmp_path)

    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=repo, text=True).strip()

    # Commit 2: PNG-only refresh commit on main
    (repo / "docs" / "assets" / "site-overview-light.png").write_bytes(
        b"\x89PNG\r\n\x1a\nupdated"
    )
    (repo / "docs" / "assets" / "social-preview.png").write_bytes(
        b"\x89PNG\r\n\x1a\nsocial"
    )
    git("add", "docs/assets/")
    git("commit", "-m", "chore(docs): refresh Living README visual assets")
    png_sha = git("rev-parse", "HEAD")

    # Commit 3: Empty commit on main
    git("commit", "--allow-empty", "-m", "empty commit")
    empty_sha = git("rev-parse", "HEAD")

    # Commit 4: Lean proof edit on main
    nt_dir = repo / "NumberTheory"
    nt_dir.mkdir(exist_ok=True)
    (nt_dir / "Basic.lean").write_text("-- lean proof\n", encoding="utf-8")
    git("add", "NumberTheory/Basic.lean")
    git("commit", "-m", "feat(lean4): update proof")
    lean_sha = git("rev-parse", "HEAD")

    # Commit 5: site + paper edit (simulating burst merge PRs like #959 / #975)
    site_dir = repo / "site" / "src"
    site_dir.mkdir(parents=True, exist_ok=True)
    (site_dir / "index.astro").write_text(
        "---\n---\n<h1>UALBF</h1>\n", encoding="utf-8"
    )
    paper_dir = repo / "ualbf-project" / "paper"
    paper_dir.mkdir(parents=True, exist_ok=True)
    (paper_dir / "main.tex").write_text("\\documentclass{article}\n", encoding="utf-8")
    git("add", "site/", "ualbf-project/paper/")
    git("commit", "-m", "feat: update site and paper during merge burst")
    burst_mid_sha = git("rev-parse", "HEAD")

    # Commit 6: workflow + test-only edit (simulating surviving PR #972 commit eee017d)
    wf_dir = repo / ".github" / "workflows"
    wf_dir.mkdir(parents=True, exist_ok=True)
    (wf_dir / "pages.yml").write_text("name: Pages\n", encoding="utf-8")
    tests_dir = repo / "ualbf-project" / "tests"
    tests_dir.mkdir(parents=True, exist_ok=True)
    (tests_dir / "test_workflow_contracts.py").write_text("# test\n", encoding="utf-8")
    git("add", ".github/workflows/pages.yml", "ualbf-project/tests/")
    git("commit", "-m", "test: update pages workflow and contract tests")
    pages_only_sha = git("rev-parse", "HEAD")

    # Divergent branch commit for non-fast-forward test
    git("checkout", "-b", "diverged", base_sha)
    (repo / "README.md").write_text("# diverged\n", encoding="utf-8")
    git("add", "README.md")
    git("commit", "-m", "diverged")
    diverged_sha = git("rev-parse", "HEAD")
    git("checkout", "main")

    full_outputs = {
        "core": "true",
        "lean_core": "true",
        "lean_certs": "true",
        "python": "true",
        "paper": "true",
        "frontend_lint": "true",
        "frontend_static": "true",
        "frontend_full": "true",
    }
    none_outputs = {
        "core": "false",
        "lean_core": "false",
        "lean_certs": "false",
        "python": "false",
        "paper": "false",
        "frontend_lint": "false",
        "frontend_static": "false",
        "frontend_full": "false",
    }
    python_only_outputs = {
        "core": "false",
        "lean_core": "false",
        "lean_certs": "false",
        "python": "true",
        "paper": "false",
        "frontend_lint": "false",
        "frontend_static": "false",
        "frontend_full": "false",
    }

    mock_bin_dir = tmp_path / "mock_bin"
    mock_bin_dir.mkdir()
    mock_gh = mock_bin_dir / "gh"
    mock_gh.write_text(
        textwrap.dedent(
            """\
            #!/usr/bin/env bash
            set -euo pipefail
            if [ "${MOCK_GH_EXIT_CODE:-0}" != "0" ]; then
              echo "mock gh api error" >&2
              exit "${MOCK_GH_EXIT_CODE}"
            fi
            expected_endpoint="repos/${REPO}/actions/workflows/ci.yml/runs?branch=main&event=push&status=success&per_page=20"
            if [ "${1:-}" != "api" ] || [ "${2:-}" != "${expected_endpoint}" ]; then
              echo "unexpected gh args: $*" >&2
              exit 99
            fi
            cat "${MOCK_GH_RESPONSE_FILE}"
            """
        ),
        encoding="utf-8",
    )
    mock_gh.chmod(mock_gh.stat().st_mode | stat.S_IEXEC)

    def make_run(
        run_id: int,
        head_sha: str,
        *,
        conclusion: str = "success",
        head_branch: str = "main",
        repo_full_name: str = "fderuiter/quasiperfect",
    ) -> dict[str, object]:
        return {
            "id": run_id,
            "conclusion": conclusion,
            "head_branch": head_branch,
            "head_sha": head_sha,
            "head_repository": {"full_name": repo_full_name},
        }

    py_bin_dir = str(Path(sys.executable).parent)
    base_path = f"{mock_bin_dir}:{py_bin_dir}:{os.environ.get('PATH', '/usr/bin:/bin')}"

    def run_detect(
        name: str,
        env_overrides: dict[str, str],
        *,
        runs_payload: dict[str, object] | str | None = None,
        gh_exit_code: int = 0,
    ) -> dict[str, str]:
        gh_out = tmp_path / f"gh_out_{name}.txt"
        gh_out.write_text("", encoding="utf-8")
        resp_file = tmp_path / f"gh_resp_{name}.json"
        effective_before = env_overrides.get("PUSH_BEFORE", base_sha)
        if runs_payload is None:
            payload_text = json.dumps(
                {"workflow_runs": [make_run(100, effective_before)]}
            )
        elif isinstance(runs_payload, str):
            payload_text = runs_payload
        else:
            payload_text = json.dumps(runs_payload)
        resp_file.write_text(payload_text, encoding="utf-8")
        env = {
            "PATH": base_path,
            "GITHUB_OUTPUT": str(gh_out),
            "EVENT_NAME": "push",
            "GH_TOKEN": "test-token",
            "REPO": "fderuiter/quasiperfect",
            "CURRENT_RUN_ID": "999",
            "PR_NUMBER": "",
            "PUSH_BEFORE": base_sha,
            "PUSH_SHA": png_sha,
            "PUSH_FORCED": "false",
            "REF_NAME": "refs/heads/main",
            "MOCK_GH_RESPONSE_FILE": str(resp_file),
            "MOCK_GH_EXIT_CODE": str(gh_exit_code),
        }
        env.update(env_overrides)
        proc = subprocess.run(
            ["bash", "-c", script],
            cwd=repo,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, f"{name} failed: {proc.stdout}\n{proc.stderr}"
        return _parse_github_output(gh_out)

    # 1. PNG-only push on main -> all optional gates false
    assert run_detect("png_only", {}) == none_outputs

    # 2. Lean proof push on main -> core, lean_core, lean_certs, python, paper, frontend_static true; frontend_lint & frontend_full false
    assert run_detect(
        "lean_push", {"PUSH_BEFORE": empty_sha, "PUSH_SHA": lean_sha}
    ) == {
        "core": "true",
        "lean_core": "true",
        "lean_certs": "true",
        "python": "true",
        "paper": "true",
        "frontend_lint": "false",
        "frontend_static": "true",
        "frontend_full": "false",
    }

    # 3. Non-push / non-PR events fail closed to full verification
    for event_name in ("schedule", "workflow_dispatch", "merge_group"):
        assert (
            run_detect(f"event_{event_name}", {"EVENT_NAME": event_name})
            == full_outputs
        )

    # 4. Zero-SHA before value fails closed
    assert (
        run_detect(
            "zero_sha",
            {"PUSH_BEFORE": "0" * 40, "PUSH_SHA": png_sha},
        )
        == full_outputs
    )

    # 5. Force push flag fails closed even if diff is PNG-only
    assert run_detect("forced_push", {"PUSH_FORCED": "true"}) == full_outputs

    # 6. Non-fast-forward (non-ancestor) range fails closed
    assert (
        run_detect(
            "non_ancestor",
            {"PUSH_BEFORE": diverged_sha, "PUSH_SHA": png_sha},
        )
        == full_outputs
    )

    # 7. Identical before and after SHAs fail closed
    assert (
        run_detect("same_sha", {"PUSH_BEFORE": png_sha, "PUSH_SHA": png_sha})
        == full_outputs
    )

    # 8. Empty commit (empty diff) fails closed
    assert (
        run_detect("empty_diff", {"PUSH_BEFORE": png_sha, "PUSH_SHA": empty_sha})
        == full_outputs
    )

    # 9. Missing/unresolvable commit SHA (git error) fails closed
    assert (
        run_detect(
            "missing_commit",
            {"PUSH_BEFORE": "deadbeef" * 5, "PUSH_SHA": png_sha},
        )
        == full_outputs
    )

    # 10. Non-main push ref fails closed
    assert (
        run_detect("non_main_ref", {"REF_NAME": "refs/heads/release"}) == full_outputs
    )

    # 11. Single-commit non-Lean push where last successful main push SHA equals PUSH_BEFORE
    assert (
        run_detect(
            "single_commit_pages_only",
            {"PUSH_BEFORE": burst_mid_sha, "PUSH_SHA": pages_only_sha},
            runs_payload={"workflow_runs": [make_run(200, burst_mid_sha)]},
        )
        == python_only_outputs
    )

    # 12. Burst merge (0165ce0..eee017d pattern): PUSH_BEFORE..PUSH_SHA is python_only,
    #     but DIFF_BASE resolves to earlier last successful main push commit and classifies all 5 flags true
    assert (
        run_detect(
            "burst_merge_cumulative",
            {"PUSH_BEFORE": burst_mid_sha, "PUSH_SHA": pages_only_sha},
            runs_payload={"workflow_runs": [make_run(150, empty_sha)]},
        )
        == full_outputs
    )

    # 13. API run filtering skips CURRENT_RUN_ID, non-success, non-main, foreign repo,
    #     invalid SHA, PUSH_SHA, missing commit, and non-ancestor, selecting the valid ancestor run
    assert (
        run_detect(
            "api_filtering_selects_valid_ancestor",
            {"PUSH_BEFORE": burst_mid_sha, "PUSH_SHA": pages_only_sha},
            runs_payload={
                "workflow_runs": [
                    make_run(999, empty_sha),  # CURRENT_RUN_ID
                    make_run(301, empty_sha, conclusion="failure"),
                    make_run(302, empty_sha, head_branch="release"),
                    make_run(303, empty_sha, repo_full_name="attacker/quasiperfect"),
                    make_run(304, "not-a-sha"),
                    make_run(305, pages_only_sha),  # equals PUSH_SHA
                    make_run(306, "cafebabe" * 5),  # missing commit
                    make_run(307, diverged_sha),  # non-ancestor
                    make_run(308, burst_mid_sha),  # valid ancestor == PUSH_BEFORE
                ]
            },
        )
        == python_only_outputs
    )

    # 14. GitHub API error fails closed
    assert (
        run_detect(
            "api_error",
            {"PUSH_BEFORE": burst_mid_sha, "PUSH_SHA": pages_only_sha},
            gh_exit_code=1,
        )
        == full_outputs
    )

    # 15. Malformed JSON fails closed
    assert (
        run_detect(
            "malformed_json",
            {"PUSH_BEFORE": burst_mid_sha, "PUSH_SHA": pages_only_sha},
            runs_payload="{not valid json",
        )
        == full_outputs
    )

    # 16. Empty workflow_runs list fails closed
    assert (
        run_detect(
            "empty_runs",
            {"PUSH_BEFORE": burst_mid_sha, "PUSH_SHA": pages_only_sha},
            runs_payload={"workflow_runs": []},
        )
        == full_outputs
    )

    # 17. Only non-ancestor / diverged base SHA returned fails closed
    assert (
        run_detect(
            "only_diverged_run",
            {"PUSH_BEFORE": burst_mid_sha, "PUSH_SHA": pages_only_sha},
            runs_payload={"workflow_runs": [make_run(401, diverged_sha)]},
        )
        == full_outputs
    )

    # 18. Candidate SHA that is a descendant of PUSH_BEFORE (not an ancestor of PUSH_BEFORE) fails closed
    assert (
        run_detect(
            "descendant_of_push_before",
            {"PUSH_BEFORE": empty_sha, "PUSH_SHA": pages_only_sha},
            runs_payload={"workflow_runs": [make_run(402, burst_mid_sha)]},
        )
        == full_outputs
    )
