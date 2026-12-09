import json
import sys
from pathlib import Path

import pytest

import auto_merge_policy


def _repo_root() -> Path:
    return auto_merge_policy.resolve_repo_root()


def test_core_and_omitted_critical_files_are_blocked():
    blocked_paths = [
        # Original core paths
        "ualbf-project/rust-engine/src/main.rs",
        "ualbf-project/lean4-proofs/Validator.lean",
        "ualbf-project/verification-lib/Cargo.toml",
        "ualbf-project/bounds_manifest.json",
        "ualbf-project/metadata_manifest.json",
        "ualbf-project/schema_manifest.json",
        "ualbf-project/proof_manifest.json",
        "docs_manifest.json",
        "ualbf-project/auditor.py",
        "ualbf-project/cert_util.py",
        "ualbf-project/verify_cert.py",
        "ualbf-project/verify_metadata.py",
        "ualbf-project/time_utils.py",
        "ualbf-project/Makefile",
        ".github/workflows/auto-merge.yml",
        "Cargo.toml",
        "Cargo.lock",
        "flake.nix",
        "flake.lock",
        # Previously omitted critical paths that must fail closed
        "pyproject.toml",
        "ualbf-project/hash_util.py",
        "ualbf-project/env_util.py",
        "ualbf-project/matrix_utils.py",
        "env_manifest.json",
        "env_manifest.schema.json",
        ".flake8",
        "ualbf-project/scripts/check_literals.py",
        "ualbf-project/scripts/sample_script.py",
        "ualbf-project/scripts/auto_merge_policy.py",
        "ualbf-project/tests/test_bounds_validation.py",
        "ualbf-project/tests/test_tiered_quality_gates.py",
        # Authoritative documentation and newly added unlisted files
        "README.md",
        "ualbf-project/TCB.md",
        "ualbf-project/ENV_REFERENCE.md",
        "ualbf-project/paper/main.tex",
        "brand_new_unlisted_file.py",
        "ualbf-project/new_unregistered_module.py",
        # Frontend site sources, audit suite, and Lighthouse config must never auto-merge
        ".lighthouserc.json",
        "site/astro.config.mjs",
        "site/biome.json",
        "site/package.json",
        "site/package-lock.json",
        "site/src/pages/index.astro",
        "site/src/styles/global.css",
        "site/src/components/islands/Mod8SieveIsland.tsx",
        "site/src/pages/unregistered.astro",
        "site-audit/package.json",
        "site-audit/package-lock.json",
        "site-audit/tests/accessibility.spec.mjs",
    ]
    for path in blocked_paths:
        decision = auto_merge_policy.evaluate_pr_files_from_manifest([path])
        assert decision.allowed is False, (
            f"Expected path to be blocked by allowlist: {path}"
        )
        assert path in decision.blocked_files


def test_informal_docs_and_scratch_prototypes_are_allowed():
    allowed_paths = [
        "ualbf-project/TODO.md",
        ".jules/skills/tdd/SKILL.md",
        "ualbf-project/prototypes/pyproject.toml",
        "ualbf-project/prototypes/sample_proto.py",
    ]
    decision = auto_merge_policy.evaluate_pr_files_from_manifest(allowed_paths)
    assert decision.allowed is True, f"Expected allowlisted paths to pass: {decision}"
    assert decision.blocked_files == ()


def test_mixed_informal_and_blocked_file_is_rejected():
    files = [
        "ualbf-project/TODO.md",
        "ualbf-project/hash_util.py",
    ]
    decision = auto_merge_policy.evaluate_pr_files_from_manifest(files)
    assert decision.allowed is False
    assert decision.blocked_files == ("ualbf-project/hash_util.py",)


@pytest.mark.parametrize(
    "empty_input",
    [
        [],
        [""],
        ["   ", "\n", "\t"],
    ],
)
def test_empty_file_list_fails_closed(empty_input):
    decision = auto_merge_policy.evaluate_pr_files_from_manifest(empty_input)
    assert decision.allowed is False
    assert "empty" in decision.reason.lower()


@pytest.mark.parametrize(
    "suspicious_path",
    [
        "ualbf-project/prototypes/../hash_util.py",
        "ualbf-project/prototypes/sub/../../hash_util.py",
        "/ualbf-project/TODO.md",
        "ualbf-project\\prototypes\\proto.py",
        "ualbf-project/prototypes/",
        "../docs_manifest.json",
    ],
)
def test_traversal_and_malformed_paths_fail_closed(suspicious_path):
    decision = auto_merge_policy.evaluate_pr_files_from_manifest([suspicious_path])
    assert decision.allowed is False
    assert suspicious_path in decision.blocked_files


def test_over_100_files_evaluated_in_full(tmp_path):
    synthetic_manifest = tmp_path / "docs_manifest.json"
    manifest_data = {
        f".jules/skills/skill-{idx:03d}/SKILL.md": "informal" for idx in range(105)
    }
    synthetic_manifest.write_text(json.dumps(manifest_data), encoding="utf-8")

    informal_docs = sorted(auto_merge_policy.load_informal_docs(synthetic_manifest))
    assert len(informal_docs) > 100, (
        "Expected synthetic manifest to have >100 informal entries to test "
        "full evaluation beyond GitHub's 100-item page size."
    )

    # All >100 informal files should be allowed
    allowed_decision = auto_merge_policy.evaluate_pr_files_from_manifest(
        informal_docs, manifest_path=synthetic_manifest
    )
    assert allowed_decision.allowed is True

    # Adding a blocked file beyond index 100 must still block auto-merge
    files_with_late_blocked = list(informal_docs) + ["pyproject.toml"]
    assert len(files_with_late_blocked) > 100
    blocked_decision = auto_merge_policy.evaluate_pr_files_from_manifest(
        files_with_late_blocked, manifest_path=synthetic_manifest
    )
    assert blocked_decision.allowed is False
    assert blocked_decision.blocked_files == ("pyproject.toml",)


def test_missing_or_malformed_manifest_fails_closed(tmp_path):
    missing_manifest = tmp_path / "does_not_exist.json"
    decision_missing = auto_merge_policy.evaluate_pr_files_from_manifest(
        ["ualbf-project/TODO.md"], manifest_path=missing_manifest
    )
    assert decision_missing.allowed is False

    malformed_manifest = tmp_path / "malformed.json"
    malformed_manifest.write_text("{ invalid json", encoding="utf-8")
    decision_malformed = auto_merge_policy.evaluate_pr_files_from_manifest(
        ["ualbf-project/TODO.md"], manifest_path=malformed_manifest
    )
    assert decision_malformed.allowed is False

    wrong_type_manifest = tmp_path / "wrong_type.json"
    wrong_type_manifest.write_text(json.dumps(["not", "a", "dict"]), encoding="utf-8")
    decision_wrong_type = auto_merge_policy.evaluate_pr_files_from_manifest(
        ["ualbf-project/TODO.md"], manifest_path=wrong_type_manifest
    )
    assert decision_wrong_type.allowed is False


def test_cli_main_exit_codes_and_output(tmp_path, capsys):
    # Allowed informal file
    allowed_file = tmp_path / "allowed.txt"
    allowed_file.write_text("ualbf-project/TODO.md\n", encoding="utf-8")
    rc = auto_merge_policy.main([str(allowed_file)])
    out = capsys.readouterr().out
    assert rc == 0
    assert "AUTO_MERGE_ALLOWED=1" in out

    # Blocked file
    blocked_file = tmp_path / "blocked.txt"
    blocked_file.write_text("ualbf-project/hash_util.py\n", encoding="utf-8")
    rc = auto_merge_policy.main([str(blocked_file)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "AUTO_MERGE_ALLOWED=0" in out
    assert "ualbf-project/hash_util.py" in out

    # Empty file list
    empty_file = tmp_path / "empty.txt"
    empty_file.write_text("", encoding="utf-8")
    rc = auto_merge_policy.main([str(empty_file)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "AUTO_MERGE_ALLOWED=0" in out

    # Missing file list
    rc = auto_merge_policy.main([str(tmp_path / "missing.txt")])
    out = capsys.readouterr().out
    assert rc == 1
    assert "AUTO_MERGE_ALLOWED=0" in out


def test_auto_merge_workflow_uses_paginated_fetch_and_trusted_policy():
    workflow_path = _repo_root() / ".github" / "workflows" / "auto-merge.yml"
    content = workflow_path.read_text(encoding="utf-8")

    assert "gh api --paginate" in content
    assert "gh pr view" not in content
    assert "ref: ${{ github.event.pull_request.base.ref }}" in content
    assert "git fetch" not in content
    assert "ualbf-project/scripts/auto_merge_policy.py" in content
    assert (
        "ualbf-project/scripts/validate_docs.py --classify-only pr_files.txt" in content
    )
    assert "is_core_file()" not in content


def test_prefix_rule_allows_new_skill_and_exact_authoritative_overrides(tmp_path):
    # Live manifest allows brand-new skill files under .jules/skills/ via prefix_rules
    decision_new_skill = auto_merge_policy.evaluate_pr_files_from_manifest(
        [".jules/skills/brand-new-skill/SKILL.md"]
    )
    assert decision_new_skill.allowed is True

    # Unregistered markdown outside prefix rules fails closed
    decision_unregistered = auto_merge_policy.evaluate_pr_files_from_manifest(
        ["docs/unregistered.md"]
    )
    assert decision_unregistered.allowed is False

    # Exact authoritative entry inside an informal prefix blocks auto-merge
    synthetic_manifest = tmp_path / "docs_manifest.json"
    synthetic_manifest.write_text(
        json.dumps(
            {
                ".jules/skills/locked/SKILL.md": "authoritative",
                "prefix_rules": {".jules/skills/": "informal"},
            }
        ),
        encoding="utf-8",
    )
    decision_override = auto_merge_policy.evaluate_pr_files_from_manifest(
        [".jules/skills/locked/SKILL.md"], manifest_path=synthetic_manifest
    )
    assert decision_override.allowed is False
    assert decision_override.blocked_files == (".jules/skills/locked/SKILL.md",)


def test_auto_merge_policy_and_validate_docs_classify_only_agree(tmp_path):
    import subprocess

    repo_root = _repo_root()
    validate_script = repo_root / "ualbf-project" / "scripts" / "validate_docs.py"

    # (path, expected_auto_merge_allowed)
    cases = [
        (".jules/skills/new-guide/SKILL.md", True),
        ("ualbf-project/TODO.md", True),
        ("ualbf-project/ENV_REFERENCE.md", False),
        ("README.md", False),
        ("UNREGISTERED_GUIDE.md", False),
        (".jules/skills/../README.md", False),
        ("/etc/passwd", False),
    ]
    for test_path, expected_allowed in cases:
        policy_decision = auto_merge_policy.evaluate_pr_files_from_manifest([test_path])
        assert policy_decision.allowed is expected_allowed, (
            f"Policy mismatch for {test_path}: {policy_decision}"
        )

        pr_file = tmp_path / "pr_files.txt"
        pr_file.write_text(f"{test_path}\n", encoding="utf-8")
        res = subprocess.run(
            [sys.executable, str(validate_script), "--classify-only", str(pr_file)],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
        )
        validate_allows_auto_merge = (
            res.returncode == 0 and "AUTHORITATIVE_TOUCHED=1" not in res.stdout
        )
        assert validate_allows_auto_merge is expected_allowed, (
            f"validate_docs --classify-only disagreed on {test_path}: rc={res.returncode}, out={res.stdout!r}, err={res.stderr!r}"
        )


def test_site_lockfile_without_flake_nix_fails_closed_even_if_allowlisted(tmp_path):
    """site/package-lock.json without flake.nix must always fail closed to prevent siteNpmDepsHash drift."""
    synthetic_manifest = tmp_path / "docs_manifest.json"
    synthetic_manifest.write_text(
        json.dumps({"site/package-lock.json": "informal"}),
        encoding="utf-8",
    )

    decision_lockfile_only = auto_merge_policy.evaluate_pr_files_from_manifest(
        ["site/package-lock.json", "site/package.json"],
        manifest_path=synthetic_manifest,
    )
    assert decision_lockfile_only.allowed is False
    assert "site/package-lock.json" in decision_lockfile_only.blocked_files
    assert "site/package.json" in decision_lockfile_only.blocked_files
    assert "siteNpmDepsHash" in decision_lockfile_only.reason

    # Even when flake.nix is also modified, flake.nix is never allowlisted for auto-merge
    decision_both = auto_merge_policy.evaluate_pr_files_from_manifest(
        ["site/package-lock.json", "flake.nix"],
        manifest_path=synthetic_manifest,
    )
    assert decision_both.allowed is False
    assert "flake.nix" in decision_both.blocked_files


def test_ci_workflow_guards_nix_site_npm_deps_hash():
    """ci.yml must gate site/package-lock.json updates against flake.nix siteNpmDepsHash drift."""
    ci_path = _repo_root() / ".github" / "workflows" / "ci.yml"
    content = ci_path.read_text(encoding="utf-8")

    # detect-changes delegates to classify_ci_paths.py and emits site_lockfile_without_flake
    assert "site_lockfile_without_flake" in content
    assert "python3 ualbf-project/scripts/classify_ci_paths.py" in content
    classifier_content = (
        _repo_root() / "ualbf-project" / "scripts" / "classify_ci_paths.py"
    ).read_text(encoding="utf-8")
    assert '"site/package-lock.json"' in classifier_content
    assert '"flake.nix"' in classifier_content

    # verify-python runs unconditionally on PRs and enforces the lockfile-without-flake guard
    assert "needs: [build-verification-lib, detect-changes]" in content
    assert (
        "needs.detect-changes.outputs.site_lockfile_without_flake == 'true'" in content
    )

    # verify-frontend builds checks.${NIX_ARCH}.site (matching pages.yml) and frontend-static
    assert 'nix build ".#checks.${NIX_ARCH}.site"' in content
    assert 'nix build ".#checks.${NIX_ARCH}.frontend-static"' in content
