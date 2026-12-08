import json
import sys
from pathlib import Path

import pytest

# Add ualbf-project/scripts to sys.path so auto_merge_policy can be imported
_SCRIPTS_DIR = Path(__file__).resolve().parent.parent / "scripts"
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

import auto_merge_policy  # noqa: E402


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
        "ualbf-project/paper/main.tex",
        "brand_new_unlisted_file.py",
        "ualbf-project/new_unregistered_module.py",
        # Frontend site sources, audit suite, and Lighthouse config must never auto-merge
        ".lighthouserc.json",
        "site/astro.config.mjs",
        "site/biome.json",
        "site/package.json",
        "site/src/pages/index.astro",
        "site/src/styles/global.css",
        "site/src/components/islands/Mod8SieveIsland.tsx",
        "site/src/pages/unregistered.astro",
        "site-audit/package.json",
        "site-audit/tests/accessibility.spec.mjs",
    ]
    for path in blocked_paths:
        decision = auto_merge_policy.evaluate_pr_files_from_manifest([path])
        assert (
            decision.allowed is False
        ), f"Expected path to be blocked by allowlist: {path}"
        assert path in decision.blocked_files


def test_informal_docs_and_scratch_prototypes_are_allowed():
    allowed_paths = [
        "ualbf-project/TODO.md",
        "ualbf-project/paper/telemetry.tex",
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
