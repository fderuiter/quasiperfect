"""Unit tests for validate_docs CLI, mock-repo orchestration, spec sync, and PR file classification."""

import io
import json
import os
import shutil
import sys
from pathlib import Path
from unittest import mock

import pytest
import validate_docs

project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
scripts_dir = os.path.join(project_root, "scripts")


@pytest.fixture(autouse=True)
def _isolate_validate_tuning_guide(monkeypatch):
    """Ensure mock validate_tuning_guide is used instead of a cached scripts module."""
    monkeypatch.setitem(
        sys.modules,
        "validate_tuning_guide",
        mock.MagicMock(validate_tuning_guide=lambda _path: True),
    )


def _setup_mock_repo(
    tmp_path, manifest_data=None, create_manifest=True, malformed_manifest=False
):
    """Set up a mock repository structure under tmp_path with scripts/validate_docs.py present."""
    repo_root = tmp_path
    ualbf_dir = repo_root / "ualbf-project"
    scripts_dir = ualbf_dir / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)

    # Copy/place validate_docs.py and manifest_util.py in the mock repo so subprocess imports resolve cleanly
    mock_validate_docs_path = scripts_dir / "validate_docs.py"
    with open(validate_docs.__file__, encoding="utf-8") as f:
        mock_validate_docs_path.write_text(f.read(), encoding="utf-8")

    real_manifest_util = Path(project_root) / "manifest_util.py"
    (ualbf_dir / "manifest_util.py").write_text(
        real_manifest_util.read_text(encoding="utf-8"), encoding="utf-8"
    )

    shutil.copytree(
        Path(project_root) / "docs_validation_lib",
        ualbf_dir / "docs_validation_lib",
        ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
    )

    # Mock validate_tuning_guide in mock scripts dir
    mock_tuning_guide = scripts_dir / "validate_tuning_guide.py"
    mock_tuning_guide.write_text(
        "def validate_tuning_guide(path):\n    return True\n", encoding="utf-8"
    )

    manifest_path = repo_root / "docs_manifest.json"
    if create_manifest:
        if malformed_manifest:
            manifest_path.write_text("{ malformed json ...", encoding="utf-8")
        else:
            if manifest_data is None:
                manifest_data = {
                    "README.md": "authoritative",
                    "DOCS.md": "informal",
                }
            manifest_path.write_text(
                json.dumps(manifest_data, indent=2), encoding="utf-8"
            )

    return repo_root, mock_validate_docs_path


def test_missing_docs_manifest(tmp_path, monkeypatch):
    repo_root, mock_script = _setup_mock_repo(tmp_path, create_manifest=False)

    monkeypatch.setattr(sys, "argv", [str(mock_script)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        validate_docs.main()

    assert exc_info.value.code == 1
    assert "docs_manifest.json not found" in captured_err.getvalue()


def test_malformed_docs_manifest(tmp_path, monkeypatch):
    repo_root, mock_script = _setup_mock_repo(
        tmp_path, create_manifest=True, malformed_manifest=True
    )

    monkeypatch.setattr(sys, "argv", [str(mock_script)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        validate_docs.main()

    assert exc_info.value.code == 1
    assert "Invalid JSON in docs_manifest.json" in captured_err.getvalue()


def test_unregistered_markdown_file_detected(tmp_path, monkeypatch):
    manifest = {"README.md": "authoritative"}
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    # Create registered README.md and unregistered UNREGISTERED.md
    (repo_root / "README.md").write_text("# README", encoding="utf-8")
    (repo_root / "UNREGISTERED.md").write_text("# Unregistered", encoding="utf-8")

    monkeypatch.setattr(sys, "argv", [str(mock_script)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        validate_docs.main()

    assert exc_info.value.code == 1
    assert "UNREGISTERED.md" in captured_err.getvalue()


def test_missing_registered_file_causes_exit(tmp_path, monkeypatch):
    manifest = {
        "README.md": "authoritative",
        ".agents/skills/tdd/SKILL.md": "informal",
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    (repo_root / "README.md").write_text("# README", encoding="utf-8")

    monkeypatch.setattr(sys, "argv", [str(mock_script)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        validate_docs.main()

    assert exc_info.value.code == 1
    err_out = captured_err.getvalue()
    assert "do not exist on disk" in err_out
    assert ".agents/skills/tdd/SKILL.md" in err_out


def test_ignores_agents_skills_but_scans_jules_skills(tmp_path, monkeypatch):
    manifest = {
        "README.md": "authoritative",
        ".jules/skills/tdd/SKILL.md": "informal",
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    (repo_root / "README.md").write_text("# README", encoding="utf-8")

    # Registered .jules/skills file exists on disk
    jules_skill = repo_root / ".jules" / "skills" / "tdd" / "SKILL.md"
    jules_skill.parent.mkdir(parents=True, exist_ok=True)
    jules_skill.write_text("# TDD Skill", encoding="utf-8")

    # Unregistered .agents/skills file should be ignored by hidden-dir walk
    agents_skill = repo_root / ".agents" / "skills" / "tdd" / "SKILL.md"
    agents_skill.parent.mkdir(parents=True, exist_ok=True)
    agents_skill.write_text("# Legacy Agent Skill", encoding="utf-8")

    monkeypatch.setattr(sys, "argv", [str(mock_script)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))
    monkeypatch.setattr(validate_docs, "validate_spec_sync", lambda _root: True)

    validate_docs.main()

    # Adding an unregistered file under .jules/skills/ must still be caught
    unregistered_jules = repo_root / ".jules" / "skills" / "extra" / "SKILL.md"
    unregistered_jules.parent.mkdir(parents=True, exist_ok=True)
    unregistered_jules.write_text("# Unregistered Jules Skill", encoding="utf-8")

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        validate_docs.main()

    assert exc_info.value.code == 1
    assert ".jules/skills/extra/SKILL.md" in captured_err.getvalue()


def test_build_directories_excluded(tmp_path, monkeypatch):
    manifest = {"README.md": "authoritative"}
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    (repo_root / "README.md").write_text("# README", encoding="utf-8")

    # Create markdown files inside build directories that should be excluded
    exclude_dirs = [
        ".lake",
        "lake-packages",
        "target",
        "node_modules",
        "build",
        ".git",
        "venv",
        ".venv",
        ".direnv",
        "lean-built",
        "result",
        "test-env",
    ]
    for ed in exclude_dirs:
        d = repo_root / ed
        d.mkdir(parents=True, exist_ok=True)
        (d / "excluded.md").write_text("# Excluded", encoding="utf-8")

    monkeypatch.setattr(sys, "argv", [str(mock_script)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))

    monkeypatch.syspath_prepend(str(repo_root / "ualbf-project" / "scripts"))
    monkeypatch.setattr(validate_docs, "validate_spec_sync", lambda repo_root: True)

    validate_docs.main()


def test_pr_argument_parsing_and_authoritative_doc(tmp_path, monkeypatch):
    manifest = {
        "README.md": "authoritative",
        "GUIDE.md": "informal",
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    (repo_root / "README.md").write_text("# README", encoding="utf-8")
    (repo_root / "GUIDE.md").write_text("# GUIDE", encoding="utf-8")

    # Case 1: PR argument file contains registered authoritative document
    pr_file = repo_root / "pr_modified.txt"
    pr_file.write_text("README.md\nGUIDE.md\n", encoding="utf-8")

    monkeypatch.setattr(sys, "argv", [str(mock_script), str(pr_file)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))

    captured_out = io.StringIO()
    monkeypatch.setattr(sys, "stdout", captured_out)

    validate_docs.main()

    out = captured_out.getvalue()
    assert "Authoritative document modified: README.md" in out
    assert "AUTHORITATIVE_TOUCHED=1" in out


def test_pr_argument_unregistered_file_causes_exit(tmp_path, monkeypatch):
    manifest = {
        "README.md": "authoritative",
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    (repo_root / "README.md").write_text("# README", encoding="utf-8")

    pr_file = repo_root / "pr_modified.txt"
    pr_file.write_text("README.md\nNEW_DOC.md\n", encoding="utf-8")

    monkeypatch.setattr(sys, "argv", [str(mock_script), str(pr_file)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    with pytest.raises(SystemExit) as exc_info:
        validate_docs.main()

    assert exc_info.value.code == 1
    assert (
        "PR introduces a documentation file 'NEW_DOC.md' not registered in docs_manifest.json"
        in captured_err.getvalue()
    )


def test_pr_argument_authoritative_c_header(tmp_path, monkeypatch):
    manifest = {
        "README.md": "authoritative",
        "ualbf-project/lean4-proofs/schema_generated.h": "authoritative",
        "ualbf-project/lean4-proofs/include/verification_lib.h": "authoritative",
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    (repo_root / "README.md").write_text("# README", encoding="utf-8")
    header1 = repo_root / "ualbf-project" / "lean4-proofs" / "schema_generated.h"
    header1.parent.mkdir(parents=True, exist_ok=True)
    header1.write_text("// schema generated header\n", encoding="utf-8")

    header2 = (
        repo_root / "ualbf-project" / "lean4-proofs" / "include" / "verification_lib.h"
    )
    header2.parent.mkdir(parents=True, exist_ok=True)
    header2.write_text("// verification lib header\n", encoding="utf-8")

    pr_file = repo_root / "pr_modified.txt"
    pr_file.write_text(
        "ualbf-project/lean4-proofs/schema_generated.h\nualbf-project/lean4-proofs/include/verification_lib.h\n",
        encoding="utf-8",
    )

    monkeypatch.setattr(sys, "argv", [str(mock_script), str(pr_file)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))

    captured_out = io.StringIO()
    monkeypatch.setattr(sys, "stdout", captured_out)

    validate_docs.main()

    out = captured_out.getvalue()
    assert (
        "Authoritative document modified: ualbf-project/lean4-proofs/schema_generated.h"
        in out
    )
    assert (
        "Authoritative document modified: ualbf-project/lean4-proofs/include/verification_lib.h"
        in out
    )
    assert "AUTHORITATIVE_TOUCHED=1" in out


class TestSpecSyncValidation:
    def test_validate_spec_sync_pass(self):
        repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
        # Run validate_spec_sync on clean repo root
        result = validate_docs.validate_spec_sync(repo_root)
        assert result is True

    def test_validate_spec_sync_from_ualbf_project_dir(self):
        repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
        # Run validate_spec_sync when ualbf-project subdirectory is passed as repo_root
        result = validate_docs.validate_spec_sync(repo_root)
        assert result is True

    def test_validate_spec_sync_detects_mismatch(self, isolated_workspace):
        repo_root = str(isolated_workspace.root)
        bounds_path = isolated_workspace.project_dir / "bounds_manifest.json"
        spec_full = isolated_workspace.project_dir / "rust-engine/src/ffi_generated.rs"

        original_bounds = bounds_path.read_text(encoding="utf-8")
        original_spec = spec_full.read_text(encoding="utf-8")

        # Modify bounds manifest content inside isolated_workspace
        data = json.loads(original_bounds)
        data["omega_bounds"]["prasad_sunitha"]["proof_bound"] = 99
        bounds_path.write_text(json.dumps(data, indent=2), encoding="utf-8")

        # validate_spec_sync should detect mismatch without modifying generated spec files
        result = validate_docs.validate_spec_sync(repo_root)
        assert result is False

        # Confirm original generated spec file content was never modified
        assert spec_full.read_text(encoding="utf-8") == original_spec

    def test_validate_spec_sync_detects_verification_lib_h_mismatch(
        self, isolated_workspace
    ):
        repo_root = str(isolated_workspace.root)
        lib_rs_path = isolated_workspace.project_dir / "verification-lib/src/lib.rs"
        header_path = (
            isolated_workspace.project_dir / "lean4-proofs/include/verification_lib.h"
        )
        original_lib_rs = lib_rs_path.read_text(encoding="utf-8")
        original_header = header_path.read_text(encoding="utf-8")

        # Modify verification-lib/src/lib.rs inside isolated_workspace to trigger new function signature export
        dummy_fn = '\n#[no_mangle]\npub extern "C" fn ualbf_dummy_test_spec_fn() -> bool { true }\n'
        lib_rs_path.write_text(original_lib_rs + dummy_fn, encoding="utf-8")

        # validate_spec_sync should detect mismatch in verification_lib.h without modifying it
        result = validate_docs.validate_spec_sync(repo_root)
        assert result is False

        # Confirm original generated header content was never modified
        assert header_path.read_text(encoding="utf-8") == original_header

    def test_validate_spec_sync_read_only_workspace(self, isolated_workspace):
        ws_root = isolated_workspace.root
        # Make all files and directories in the isolated workspace read-only
        all_paths = list(ws_root.rglob("*")) + [ws_root]
        try:
            for p in all_paths:
                if not p.is_symlink():
                    mode = p.stat().st_mode
                    p.chmod(mode & ~0o222)
            result = validate_docs.validate_spec_sync(str(ws_root))
            assert result is True
        finally:
            for p in reversed(all_paths):
                if not p.is_symlink() and p.exists():
                    mode = p.stat().st_mode
                    p.chmod(mode | 0o200)


def test_classify_only_informal_doc_does_not_import_auditor_or_env_util(tmp_path):
    """--classify-only must not import auditor or env_util and must allow informal docs."""
    import subprocess

    manifest = {
        "README.md": "authoritative",
        "ualbf-project/TODO.md": "informal",
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    # Plant poisoned auditor.py and env_util.py that fail immediately if imported
    (repo_root / "ualbf-project" / "auditor.py").write_text(
        'raise RuntimeError("auditor.py must not be imported in --classify-only mode")\n',
        encoding="utf-8",
    )
    (repo_root / "ualbf-project" / "env_util.py").write_text(
        'raise RuntimeError("env_util.py must not be imported in --classify-only mode")\n',
        encoding="utf-8",
    )

    pr_file = repo_root / "pr_files.txt"
    pr_file.write_text("ualbf-project/TODO.md\n", encoding="utf-8")

    res = subprocess.run(
        [sys.executable, str(mock_script), "--classify-only", str(pr_file)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"stderr: {res.stderr}"
    assert "AUTHORITATIVE_TOUCHED=1" not in res.stdout


def test_classify_only_flags_authoritative_doc(tmp_path):
    """--classify-only flags authoritative documents without importing auditor or env_util."""
    import subprocess

    manifest = {
        "README.md": "authoritative",
        "ualbf-project/TODO.md": "informal",
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)
    (repo_root / "ualbf-project" / "auditor.py").write_text(
        'raise RuntimeError("auditor.py must not be imported")\n', encoding="utf-8"
    )
    (repo_root / "ualbf-project" / "env_util.py").write_text(
        'raise RuntimeError("env_util.py must not be imported")\n', encoding="utf-8"
    )

    pr_file = repo_root / "pr_files.txt"
    pr_file.write_text("README.md\nualbf-project/TODO.md\n", encoding="utf-8")

    res = subprocess.run(
        [sys.executable, str(mock_script), "--classify-only", str(pr_file)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"stderr: {res.stderr}"
    assert "Authoritative document modified: README.md" in res.stdout
    assert "AUTHORITATIVE_TOUCHED=1" in res.stdout


def test_classify_only_rejects_unregistered_md_and_tex(tmp_path):
    """--classify-only exits 1 for unregistered .md and .tex files."""
    import subprocess

    manifest = {"README.md": "authoritative"}
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    for unregistered_path in ("NEW_DOC.md", "ualbf-project/paper/sections/99_new.tex"):
        pr_file = repo_root / "pr_files.txt"
        pr_file.write_text(f"{unregistered_path}\n", encoding="utf-8")

        res = subprocess.run(
            [sys.executable, str(mock_script), "--classify-only", str(pr_file)],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
        )
        assert res.returncode == 1
        assert unregistered_path in res.stderr


def test_validate_docs_fresh_checkout_and_generated_telemetry_tex(
    tmp_path, monkeypatch
):
    """validate_docs passes without telemetry.tex on disk and ignores locally generated telemetry.tex."""
    manifest = {
        "README.md": "authoritative",
        "ualbf-project/paper/main.tex": "authoritative",
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)
    (repo_root / "README.md").write_text("# README\n", encoding="utf-8")

    paper_dir = repo_root / "ualbf-project" / "paper"
    paper_dir.mkdir(parents=True, exist_ok=True)
    (paper_dir / "main.tex").write_text("\\input{telemetry.tex}\n", encoding="utf-8")

    monkeypatch.setattr(sys, "argv", [str(mock_script)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))
    monkeypatch.setattr(validate_docs, "validate_spec_sync", lambda _root: True)
    monkeypatch.setattr(validate_docs, "validate_toolchain_sync", lambda _root: True)
    monkeypatch.setattr(validate_docs, "validate_env_manifest", lambda _root: True)
    monkeypatch.setattr(
        validate_docs, "validate_env_bounds_alignment", lambda _root: True
    )
    monkeypatch.setattr(validate_docs, "validate_env_vars", lambda _root: True)
    monkeypatch.setattr(
        validate_docs, "validate_env_docs_alignment", lambda _root: True
    )
    monkeypatch.setattr(validate_docs, "validate_doc_drift", lambda _root: True)

    # Fresh checkout: no telemetry.tex on disk
    validate_docs.main()

    # Local build artifact present: telemetry.tex is not flagged as unregistered
    (paper_dir / "telemetry.tex").write_text(
        "\\newcommand{\\TelemetryMaxLog}{37}\n", encoding="utf-8"
    )
    validate_docs.main()


def test_classify_only_allows_generated_tex_and_requires_pr_file(tmp_path):
    """--classify-only allows generated .tex files and fails closed if pr_files path is missing."""
    import subprocess

    manifest = {"README.md": "authoritative"}
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    pr_file = repo_root / "pr_files.txt"
    pr_file.write_text("ualbf-project/paper/telemetry.tex\n", encoding="utf-8")
    res = subprocess.run(
        [sys.executable, str(mock_script), "--classify-only", str(pr_file)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"stderr: {res.stderr}"
    assert "AUTHORITATIVE_TOUCHED=1" not in res.stdout

    # Missing file path fails closed
    res_missing = subprocess.run(
        [sys.executable, str(mock_script), "--classify-only"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert res_missing.returncode == 1
    assert (
        "--classify-only requires an existing PR files list path" in res_missing.stderr
    )


def test_auto_merge_workflow_split_and_core_file_rules():
    """Verify auto-merge.yml splits read-only classify and checkout-free write-only merge jobs."""
    import re

    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "auto-merge.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # Top-level permissions must be read-only (contents: read only)
    top_perm_match = re.search(
        r"^permissions:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE
    )
    assert top_perm_match is not None
    top_perm_block = top_perm_match.group(1)
    assert "contents: read" in top_perm_block
    assert "write" not in top_perm_block

    # Top-level concurrency must be scoped per PR with cancel-in-progress: true
    top_concurrency_match = re.search(
        r"^concurrency:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE
    )
    assert top_concurrency_match is not None
    top_concurrency_block = top_concurrency_match.group(1)
    assert "github.event.pull_request.number" in top_concurrency_block
    assert "cancel-in-progress: true" in top_concurrency_block

    # Split into classify and auto-approve-merge job blocks
    classify_idx = content.index("\n  classify:\n")
    merge_idx = content.index("\n  auto-approve-merge:\n")
    assert classify_idx < merge_idx
    classify_block = content[classify_idx:merge_idx]
    merge_block = content[merge_idx:]

    fork_guard = "github.event.pull_request.head.repo.full_name == github.repository"

    # classify job: read-only permissions, fork guard, checks out base.ref, paginated fetch,
    # fail-closed allowlist policy, and --classify-only docs check
    assert "github.event.pull_request.draft == false" in classify_block
    assert fork_guard in classify_block
    assert "contents: read" in classify_block
    assert "pull-requests: read" in classify_block
    assert "write" not in classify_block
    assert "ref: ${{ github.event.pull_request.base.ref }}" in classify_block
    assert "gh api --paginate" in classify_block
    assert "gh pr view" not in classify_block
    assert "auto_merge_policy.py pr_files.txt" in classify_block
    assert "validate_docs.py --classify-only pr_files.txt" in classify_block
    assert "git fetch" not in classify_block
    assert "is_core_file()" not in classify_block

    # auto-approve-merge job: depends on classify, gated on eligible == 'true' and fork guard,
    # write permissions, no checkout, and slurped review pagination
    assert "needs: classify" in merge_block
    assert "needs.classify.outputs.eligible == 'true'" in merge_block
    assert fork_guard in merge_block
    assert "contents: write" in merge_block
    assert "pull-requests: write" in merge_block
    assert "actions/checkout" not in merge_block
    assert "gh api --paginate --slurp" in merge_block
    assert "/reviews?per_page=100" in merge_block
    assert re.search(r"--jq[^\n]*\badd\b", merge_block) is not None
    assert "gh pr review" in merge_block
    assert "--approve" in merge_block
    assert "gh pr merge" in merge_block
    assert "--auto --squash" in merge_block


def test_validate_docs_rejects_unregistered_web_content_and_classify_only(tmp_path):
    """validate_docs.py rejects unregistered .astro web content files in full and --classify-only modes."""
    import subprocess

    manifest = {"README.md": "authoritative"}
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)
    (repo_root / "README.md").write_text("# README\n", encoding="utf-8")

    unregistered_page = repo_root / "site" / "src" / "pages" / "unregistered.astro"
    unregistered_page.parent.mkdir(parents=True, exist_ok=True)
    unregistered_page.write_text("<h1>Unregistered</h1>\n", encoding="utf-8")

    # Full mode rejects unregistered web content
    res_full = subprocess.run(
        [sys.executable, str(mock_script)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert res_full.returncode == 1
    assert "site/src/pages/unregistered.astro" in res_full.stderr

    # --classify-only mode rejects unregistered web content
    pr_file = repo_root / "pr_files.txt"
    pr_file.write_text("site/src/pages/unregistered.astro\n", encoding="utf-8")
    res_classify = subprocess.run(
        [sys.executable, str(mock_script), "--classify-only", str(pr_file)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert res_classify.returncode == 1
    assert "site/src/pages/unregistered.astro" in res_classify.stderr


def test_prefix_rules_allow_skills_and_reject_unregistered_md(tmp_path, monkeypatch):
    """docs_manifest.json prefix_rules cover new .jules/skills/*.md while failing closed on other unregistered .md files."""
    manifest = {
        "README.md": "authoritative",
        "prefix_rules": {
            ".jules/skills/": "informal",
        },
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)
    (repo_root / "README.md").write_text("# README\n", encoding="utf-8")

    new_skill = repo_root / ".jules" / "skills" / "new-skill" / "SKILL.md"
    new_skill.parent.mkdir(parents=True, exist_ok=True)
    new_skill.write_text("# New Skill\n", encoding="utf-8")

    monkeypatch.setattr(sys, "argv", [str(mock_script)])
    monkeypatch.setattr(validate_docs, "__file__", str(mock_script))
    monkeypatch.setattr(validate_docs, "validate_spec_sync", lambda _root: True)

    # Should pass without listing the skill individually
    validate_docs.main()

    # Adding an unregistered markdown file outside prefix_rules must fail closed
    (repo_root / "UNREGISTERED_OUTSIDE.md").write_text(
        "# Unregistered\n", encoding="utf-8"
    )
    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)
    with pytest.raises(SystemExit) as exc_info:
        validate_docs.main()
    assert exc_info.value.code == 1
    assert "UNREGISTERED_OUTSIDE.md" in captured_err.getvalue()


def test_classify_only_rejects_traversal_and_enforces_exact_precedence(tmp_path):
    """--classify-only fails closed on traversal paths and gives exact entries precedence over prefix_rules."""
    import subprocess

    manifest = {
        "README.md": "authoritative",
        ".jules/skills/protected/SKILL.md": "authoritative",
        "prefix_rules": {".jules/skills/": "informal"},
    }
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    # Exact authoritative entry inside informal prefix triggers AUTHORITATIVE_TOUCHED=1
    pr_file = repo_root / "pr_files.txt"
    pr_file.write_text(".jules/skills/protected/SKILL.md\n", encoding="utf-8")
    res = subprocess.run(
        [sys.executable, str(mock_script), "--classify-only", str(pr_file)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"stderr: {res.stderr}"
    assert "AUTHORITATIVE_TOUCHED=1" in res.stdout

    # Traversal path fails closed with exit code 1
    pr_file.write_text(".jules/skills/../README.md\n", encoding="utf-8")
    res_trav = subprocess.run(
        [sys.executable, str(mock_script), "--classify-only", str(pr_file)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert res_trav.returncode == 1
    assert "invalid or traversal path" in res_trav.stderr
