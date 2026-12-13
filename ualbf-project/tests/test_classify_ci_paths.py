"""Unit and repository-wide tests for declarative CI path classification."""

from __future__ import annotations

import io
import subprocess
from pathlib import Path

import pytest

import classify_ci_paths

REPO_ROOT = Path(__file__).resolve().parents[2]
UALBF_ROOT = REPO_ROOT / "ualbf-project"

FULL = classify_ci_paths.FULL_FLAGS
NONE = classify_ci_paths.NONE_FLAGS
FRONTEND_ONLY = classify_ci_paths.FRONTEND_ONLY_FLAGS
CORE_PYTHON_PAPER_FRONTEND_STATIC = (
    classify_ci_paths.CORE_PYTHON_PAPER_FRONTEND_STATIC_FLAGS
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
    return [line.strip() for line in output.splitlines() if line.strip()]


def _tracked_files_under(rel_dir: str) -> list[str]:
    prefix = rel_dir if rel_dir.endswith("/") else f"{rel_dir}/"
    files = [path for path in _git_ls_files() if path.startswith(prefix)]
    assert files, f"Expected tracked files under {prefix}"
    return files


def test_shared_full_pipeline_paths() -> None:
    expected_full_paths = [
        ".github/workflows/ci.yml",
        ".github/actions/setup-python/action.yml",
        ".github/actions/setup-rust/action.yml",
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

    for path in (
        "ualbf-project/proof_manifest.json",
        "ualbf-project/bounds_manifest.json",
    ):
        match = classify_ci_paths.classify_path(path)
        assert match.rule_name == "lean_and_frontend_manifests", path
        assert match.flags == CORE_PYTHON_PAPER_FRONTEND_STATIC, path
        assert match.flags.frontend_static is True
        assert match.flags.frontend_full is False


def test_every_script_in_ualbf_scripts_routes_to_exact_required_flags() -> None:
    expected_by_script = {
        "ualbf-project/scripts/classify_ci_paths.py": FULL,
        "ualbf-project/scripts/materialize_manifests.py": FULL,
        "ualbf-project/scripts/check_cert_axioms.py": CORE_PYTHON,
        "ualbf-project/scripts/check_literals.py": CORE_PYTHON,
        "ualbf-project/scripts/export_lean_specs.py": CORE_PYTHON,
        "ualbf-project/scripts/check_coverage_gates.py": CORE_PYTHON,
        "ualbf-project/scripts/check-code-quality.sh": CORE_PYTHON,
        "ualbf-project/scripts/check_lean_fmt.sh": CORE_PYTHON,
        "ualbf-project/scripts/fetch_proofwidgets_assets.sh": CORE_PYTHON,
        "ualbf-project/scripts/query_lean_theorems.lean": CORE_PYTHON,
        "ualbf-project/scripts/setup_lean_validator.sh": CORE_PYTHON,
        "ualbf-project/scripts/verify_paper_sync.py": PAPER_PYTHON,
        "ualbf-project/scripts/validate_paper.py": PAPER_PYTHON,
        "ualbf-project/scripts/parse_latex_log.py": PAPER_PYTHON,
        "ualbf-project/scripts/auto_merge_policy.py": PYTHON_ONLY,
        "ualbf-project/scripts/check_action_pins.py": PYTHON_ONLY,
        "ualbf-project/scripts/check_python_quality.py": PYTHON_ONLY,
        "ualbf-project/scripts/check_readme_humanization.py": PYTHON_ONLY,
        "ualbf-project/scripts/refresh_tcb_hashes.py": PYTHON_ONLY,
        "ualbf-project/scripts/sync_active_file_indices.py": PYTHON_ONLY,
        "ualbf-project/scripts/validate_docs.py": PYTHON_ONLY,
        "ualbf-project/scripts/validate_tuning_guide.py": PYTHON_ONLY,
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
        "ualbf-project/auditor_lib/": CORE_PYTHON,
        "ualbf-project/verifier_lib/": CORE_PYTHON,
        "ualbf-project/spec_export_lib/": CORE_PYTHON,
        "ualbf-project/metadata_lib/": CORE_PYTHON,
        "ualbf-project/cert_lib/": CORE_PYTHON_PAPER,
        "ualbf-project/paper/": PAPER_PYTHON,
    }
    for rel_dir, expected_flags in expected_by_dir.items():
        for tracked_path in _tracked_files_under(rel_dir):
            match = classify_ci_paths.classify_path(tracked_path)
            assert match.flags == expected_flags, (
                f"{tracked_path}: expected {expected_flags}, got {match.flags} (rule={match.rule_name})"
            )

    # Top-level core and paper Python entrypoints
    for path in (
        "ualbf-project/auditor.py",
        "ualbf-project/verify_cert.py",
        "ualbf-project/verify_metadata.py",
        "ualbf-project/lean_util.py",
    ):
        assert classify_ci_paths.classify_path(path).flags == CORE_PYTHON, path

    for path in (
        "ualbf-project/cert_util.py",
        "ualbf-project/cli_util.py",
        "ualbf-project/env_util.py",
        "ualbf-project/hash_util.py",
        "ualbf-project/matrix_utils.py",
        "ualbf-project/time_utils.py",
    ):
        assert classify_ci_paths.classify_path(path).flags == CORE_PYTHON_PAPER, path


def test_rust_and_lean_paths_trigger_expected_ci_flags() -> None:
    core_config_paths = [
        "ualbf-project/Cargo.toml",
        "ualbf-project/Cargo.lock",
        "ualbf-project/clippy.toml",
        "ualbf-project/rustfmt.toml",
        "ualbf-project/coverage_ratchet.json",
        "ualbf-project/profile.json",
    ]
    for path in core_config_paths:
        match = classify_ci_paths.classify_path(path)
        assert match.flags == CORE_PYTHON_PAPER, path
        assert match.flags.paper is True
        assert match.flags.frontend_static is False
        assert match.flags.frontend_full is False

    for rel_dir in (
        "ualbf-project/rust-engine/",
        "ualbf-project/verification-lib/",
    ):
        for tracked_path in _tracked_files_under(rel_dir):
            match = classify_ci_paths.classify_path(tracked_path)
            assert match.flags == CORE_PYTHON_PAPER, (
                f"{tracked_path}: expected {CORE_PYTHON_PAPER}, got {match.flags}"
            )
            assert match.flags.paper is True
            assert match.flags.frontend_static is False
            assert match.flags.frontend_full is False

    for tracked_path in _tracked_files_under("ualbf-project/lean4-proofs/"):
        match = classify_ci_paths.classify_path(tracked_path)
        assert match.flags == CORE_PYTHON_PAPER_FRONTEND_STATIC, (
            f"{tracked_path}: expected {CORE_PYTHON_PAPER_FRONTEND_STATIC}, got {match.flags}"
        )
        assert match.flags.paper is True
        assert match.flags.frontend_static is True
        assert match.flags.frontend_full is False


def test_frontend_paths_route_to_frontend_only() -> None:
    for path in (
        "site/src/lib/manifests.ts",
        "site/scripts/check-site.mjs",
        "site/package-lock.json",
        "site-audit/package.json",
        ".lighthouserc.json",
    ):
        result = classify_ci_paths.classify_paths([path])
        assert result.flags == FRONTEND_ONLY, path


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
        ".github/dependabot.yml",
        ".pre-commit-config.yaml",
        ".yamllint.yml",
        "README.md",
        "AGENTS.md",
        "ualbf-project/TODO.md",
        "ualbf-project/TCB.md",
        "ualbf-project/TUNING.md",
        "ualbf-project/ENV_REFERENCE.md",
        ".jules/skills/tdd/SKILL.md",
        "ualbf-project/prototypes/experiment.py",
    ]
    for path in static_only_paths:
        result = classify_ci_paths.classify_paths([path])
        assert result.flags == NONE, f"{path}: got {result.flags}"

    doc_allowlist = classify_ci_paths.classify_paths(
        ["ualbf-project/doc_allowlist.json"]
    )
    assert doc_allowlist.flags == PYTHON_ONLY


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
    """Replay the four audited commits verifying zero gate bypasses and zero frontend over-triggers."""
    # d0a8676 (PR #809): core Python modules + cert_util.py + dashboard + tests
    commit_d0a8676 = [
        "pyproject.toml",
        "ualbf-project/auditor.py",
        "ualbf-project/auditor_lib/bindings.py",
        "ualbf-project/auditor_lib/docs.py",
        "ualbf-project/auditor_lib/env.py",
        "ualbf-project/auditor_lib/imports.py",
        "ualbf-project/auditor_lib/json_output.py",
        "ualbf-project/auditor_lib/manifest.py",
        "ualbf-project/auditor_lib/manifest_lean.py",
        "ualbf-project/auditor_lib/staging.py",
        "ualbf-project/cert_util.py",
        "ualbf-project/dashboard/lean_status.py",
        "ualbf-project/dashboard/pipeline.py",
        "ualbf-project/dashboard/rendering.py",
        "ualbf-project/dashboard/telemetry.py",
        "ualbf-project/dashboard/trace_writer.py",
        "ualbf-project/matrix_utils.py",
        "ualbf-project/tests/test_dashboard_scope_metadata.py",
        "ualbf-project/tests/test_python_lint_config.py",
        "ualbf-project/tests/test_terminal_dashboard_integration.py",
        "ualbf-project/time_utils.py",
        "ualbf-project/verifier_lib/audit.py",
        "ualbf-project/verifier_lib/certificate.py",
        "ualbf-project/verifier_lib/cli.py",
        "ualbf-project/verifier_lib/manifest.py",
        "ualbf-project/verifier_lib/meta.py",
        "ualbf-project/verifier_lib/proof_tree.py",
        "ualbf-project/verifier_lib/trace.py",
        "ualbf-project/verifier_lib/witnesses.py",
    ]
    res_d0a8676 = classify_ci_paths.classify_paths(commit_d0a8676)
    assert res_d0a8676.flags == CORE_PYTHON_PAPER
    assert res_d0a8676.fallback_paths == ()

    # 8ddb89c (PR #799): auditor_lib, cert_lib, spec_export_lib, metadata_lib, verifier_lib, verify_cert.py
    commit_8ddb89c = [
        "pyproject.toml",
        "ualbf-project/auditor_lib/bindings.py",
        "ualbf-project/cert_lib/envelope.py",
        "ualbf-project/cert_lib/json_loader.py",
        "ualbf-project/cert_lib/schema.py",
        "ualbf-project/cert_lib/signing.py",
        "ualbf-project/dashboard/pipeline.py",
        "ualbf-project/docs_validation_lib/cli.py",
        "ualbf-project/metadata_lib/runner.py",
        "ualbf-project/spec_export_lib/runner.py",
        "ualbf-project/verifier_lib/certificate.py",
        "ualbf-project/verify_cert.py",
        "ualbf-project/verify_metadata.py",
    ]
    res_8ddb89c = classify_ci_paths.classify_paths(commit_8ddb89c)
    assert res_8ddb89c.flags == CORE_PYTHON_PAPER
    assert res_8ddb89c.fallback_paths == ()

    # d790b96 (PR #785): auditor.py, auditor_lib, cli_util.py, verifier_lib/cli.py
    commit_d790b96 = [
        "ualbf-project/auditor.py",
        "ualbf-project/auditor_lib/env.py",
        "ualbf-project/auditor_lib/json_output.py",
        "ualbf-project/auditor_lib/manifest.py",
        "ualbf-project/cli_util.py",
        "ualbf-project/tests/test_auditor_transactional_and_check.py",
        "ualbf-project/tests/test_cli_error_handling.py",
        "ualbf-project/tests/test_verify_cert_json.py",
        "ualbf-project/verifier_lib/cli.py",
    ]
    res_d790b96 = classify_ci_paths.classify_paths(commit_d790b96)
    assert res_d790b96.flags == CORE_PYTHON_PAPER
    assert res_d790b96.fallback_paths == ()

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
        io.StringIO("ualbf-project/scripts/check_literals.py\n"),
    )
    rc = classify_ci_paths.main(["--github-output", str(gh_out)])
    assert rc == 0
    assert gh_out.read_text(encoding="utf-8") == (
        "core=true\npython=true\npaper=false\nfrontend_static=false\nfrontend_full=false\n"
    )

    # Reading from a file path with unrecognized path fails closed with warning
    files_txt = tmp_path / "pr_files.txt"
    files_txt.write_text("site/package-lock.json\nunknown/file.bin\n", encoding="utf-8")
    gh_out_2 = tmp_path / "github_output_2.txt"
    rc_2 = classify_ci_paths.main([str(files_txt), "--github-output", str(gh_out_2)])
    assert rc_2 == 0
    assert gh_out_2.read_text(encoding="utf-8") == (
        "core=true\npython=true\npaper=true\nfrontend_static=true\nfrontend_full=true\n"
    )

    # Missing file returns non-zero without writing github output
    gh_out_3 = tmp_path / "github_output_3.txt"
    rc_3 = classify_ci_paths.main(
        [str(tmp_path / "does_not_exist.txt"), "--github-output", str(gh_out_3)]
    )
    assert rc_3 == 1
    assert not gh_out_3.exists()
