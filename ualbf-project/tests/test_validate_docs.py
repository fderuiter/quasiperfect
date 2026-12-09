"""
Unit tests for scripts/validate_docs.py
========================================

Covers:
  - Missing docs_manifest.json error handling
  - Malformed JSON in docs_manifest.json
  - Detection of unregistered markdown files
  - Build and virtual environment directory exclusions
  - PR argument file parsing and authoritative document flags
  - Documentation link and anchor validation
  - Specification synchronization verification
"""

import io
import json
import os
import sys
import tempfile
import unittest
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


def test_validate_auditor_doc_checks_missing_manifest(tmp_path, monkeypatch):
    repo_root, mock_script = _setup_mock_repo(tmp_path, create_manifest=True)
    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    res = validate_docs.validate_auditor_doc_checks(str(repo_root))
    assert res is True
    assert "proof_manifest.json not found" in captured_err.getvalue()


def test_validate_auditor_doc_checks_invalid_symbol_detected(tmp_path, monkeypatch):
    manifest = {"ualbf-project/TCB.md": "authoritative"}
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    proof_manifest = {
        "theorems": [
            {
                "name": "UALBF.Engine.CyclotomicGraph.forced_inclusion",
                "file": "UALBF/Engine/CyclotomicGraph.lean",
                "status": "proven",
                "checksum": "123456",
            }
        ]
    }
    (repo_root / "proof_manifest.json").write_text(
        json.dumps(proof_manifest), encoding="utf-8"
    )

    tcb = repo_root / "ualbf-project" / "TCB.md"
    tcb.parent.mkdir(parents=True, exist_ok=True)
    tcb.write_text(
        "Invalid symbol reference: `nonexistent_symbol_xyz_999`\n", encoding="utf-8"
    )

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    res = validate_docs.validate_auditor_doc_checks(str(repo_root))
    assert res is False
    err_out = captured_err.getvalue()
    assert "[DOC CHECK ERROR]" in err_out
    assert "Invalid code symbol: 'nonexistent_symbol_xyz_999'" in err_out
    assert "TCB.md:1" in err_out


def test_validate_auditor_doc_checks_unproven_theorem_detected(tmp_path, monkeypatch):
    manifest = {"ualbf-project/TCB.md": "authoritative"}
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    proof_manifest = {
        "theorems": [
            {
                "name": "UALBF.Engine.CyclotomicGraph.forced_inclusion",
                "file": "UALBF/Engine/CyclotomicGraph.lean",
                "status": "sorry",
                "checksum": "123456",
            }
        ]
    }
    (repo_root / "proof_manifest.json").write_text(
        json.dumps(proof_manifest), encoding="utf-8"
    )

    tcb = repo_root / "ualbf-project" / "TCB.md"
    tcb.parent.mkdir(parents=True, exist_ok=True)
    tcb.write_text(
        "Theorem: `UALBF.Engine.CyclotomicGraph.forced_inclusion`\n",
        encoding="utf-8",
    )

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    res = validate_docs.validate_auditor_doc_checks(str(repo_root))
    assert res is False
    err_out = captured_err.getvalue()
    assert "[DOC CHECK ERROR]" in err_out
    assert "Unproven or status-tainted theorem symbol" in err_out
    assert "status: sorry" in err_out
    assert "TCB.md:1" in err_out


def test_validate_auditor_doc_checks_unquoted_static_symbol_detected(
    tmp_path, monkeypatch
):
    manifest = {"ualbf-project/TCB.md": "authoritative"}
    repo_root, mock_script = _setup_mock_repo(tmp_path, manifest_data=manifest)

    proof_manifest = {
        "theorems": [
            {
                "name": "UALBF.Engine.CyclotomicGraph.forced_inclusion",
                "file": "UALBF/Engine/CyclotomicGraph.lean",
                "status": "proven",
                "checksum": "123456",
            }
        ]
    }
    (repo_root / "proof_manifest.json").write_text(
        json.dumps(proof_manifest), encoding="utf-8"
    )

    tcb = repo_root / "ualbf-project" / "TCB.md"
    tcb.parent.mkdir(parents=True, exist_ok=True)
    tcb.write_text(
        "We rely on UALBF.Engine.CyclotomicGraph.forced_inclusion in our proofs.\n",
        encoding="utf-8",
    )

    captured_err = io.StringIO()
    monkeypatch.setattr(sys, "stderr", captured_err)

    res = validate_docs.validate_auditor_doc_checks(str(repo_root))
    assert res is False
    err_out = captured_err.getvalue()
    assert "[DOC CHECK ERROR]" in err_out
    assert "Static unquoted symbol reference detected" in err_out
    assert "TCB.md:1" in err_out


class TestSlugifyAndAnchorExtraction(unittest.TestCase):
    def test_slugify(self):
        self.assertEqual(validate_docs.slugify("Overview"), "overview")
        self.assertEqual(
            validate_docs.slugify("1. Quick Start & Setup!"), "1-quick-start-setup"
        )
        self.assertEqual(validate_docs.slugify("Heading <a name='tag'></a>"), "heading")

    def test_extract_anchors(self):
        content = """# Main Heading

## Sub Heading

```markdown
# Ignored Code Heading
```

<a name="custom-html-anchor"></a>
### Section 2.1 (Details)
"""
        anchors = validate_docs.extract_anchors(content)
        self.assertIn("main-heading", anchors)
        self.assertIn("sub-heading", anchors)
        self.assertIn("custom-html-anchor", anchors)
        self.assertIn("section-21-details", anchors)
        self.assertNotIn("ignored-code-heading", anchors)

    def test_extract_links(self):
        content = """
Here is a [valid link](relative/doc.md#section).
![An image](images/logo.png)

```markdown
[Ignored in code](ignored.md)
```
"""
        links = validate_docs.extract_links(content)
        self.assertEqual(len(links), 2)
        self.assertEqual(links[0][1], "valid link")
        self.assertEqual(links[0][2], "relative/doc.md#section")
        self.assertEqual(links[1][1], "An image")
        self.assertEqual(links[1][2], "images/logo.png")


class TestLinkValidation(unittest.TestCase):
    def test_validate_markdown_links_success(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            doc2 = tmp_path / "doc2.md"

            doc1.write_text(
                "# Doc 1\n\nLink to [Doc 2](doc2.md#section-title).\nLink to [Self](#doc-1).\nLink to [External](https://example.com).\n",
                encoding="utf-8",
            )
            doc2.write_text(
                "# Doc 2\n\n## Section Title\n\nContent.\n", encoding="utf-8"
            )

            registered = ["doc1.md", "doc2.md"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertTrue(valid)

    def test_validate_markdown_links_missing_file(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            doc1.write_text("[Missing File](non_existent.md)\n", encoding="utf-8")

            registered = ["doc1.md"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertFalse(valid)

    def test_validate_markdown_links_missing_anchor(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            doc2 = tmp_path / "doc2.md"

            doc1.write_text(
                "[Bad Anchor](doc2.md#non-existent-anchor)\n", encoding="utf-8"
            )
            doc2.write_text("# Doc 2\n\n## Existing Section\n", encoding="utf-8")

            registered = ["doc1.md", "doc2.md"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertFalse(valid)

    def test_validate_markdown_links_skips_line_anchors_and_code_files(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            code1 = tmp_path / "Main.lean"

            doc1.write_text(
                "[Code line reference](Main.lean#L100-L120)\n", encoding="utf-8"
            )
            code1.write_text(
                'def main : IO Unit := IO.println "hello"\n', encoding="utf-8"
            )

            registered = ["doc1.md"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertTrue(valid)

    def test_validate_markdown_links_c_header_target(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            header = tmp_path / "schema.h"

            doc1.write_text(
                "# Doc 1\n\nLink to [Header](schema.h).\nLink with line [Header Line](schema.h#L20).\n",
                encoding="utf-8",
            )
            header.write_text(
                "#include <stddef.h>\n// Heading-like comment: # fake heading\n",
                encoding="utf-8",
            )

            registered = ["doc1.md", "schema.h"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertTrue(valid)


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


class TestToolchainSyncValidation(unittest.TestCase):
    def test_validate_toolchain_sync_pass(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            ualbf_dir = tmp_path / "ualbf-project"
            proofs_dir = ualbf_dir / "lean4-proofs"
            proofs_dir.mkdir(parents=True, exist_ok=True)

            (proofs_dir / "lean-toolchain").write_text(
                "leanprover/lean4:v4.30.0\n", encoding="utf-8"
            )
            (tmp_path / "README.md").write_text(
                "Version: <!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->\n",
                encoding="utf-8",
            )
            (tmp_path / "docs_manifest.json").write_text(
                json.dumps({"README.md": "authoritative"}), encoding="utf-8"
            )

            result = validate_docs.validate_toolchain_sync(tmpdir)
            self.assertTrue(result)

    def test_validate_toolchain_sync_detects_mismatch(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            ualbf_dir = tmp_path / "ualbf-project"
            proofs_dir = ualbf_dir / "lean4-proofs"
            proofs_dir.mkdir(parents=True, exist_ok=True)

            (proofs_dir / "lean-toolchain").write_text(
                "leanprover/lean4:v4.30.0\n", encoding="utf-8"
            )
            (tmp_path / "README.md").write_text(
                "Version: <!-- TOOLCHAIN_VERSION_START -->v4.29.0-rc6<!-- TOOLCHAIN_VERSION_END -->\n",
                encoding="utf-8",
            )
            (tmp_path / "docs_manifest.json").write_text(
                json.dumps({"README.md": "authoritative"}), encoding="utf-8"
            )

            captured_err = io.StringIO()
            with mock.patch("sys.stderr", captured_err):
                result = validate_docs.validate_toolchain_sync(tmpdir)
            self.assertFalse(result)
            self.assertIn("expected version 'v4.30.0'", captured_err.getvalue())

    def test_sync_toolchain_docs_rewrites_markers(self):
        import export_lean_specs

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            ualbf_dir = tmp_path / "ualbf-project"
            proofs_dir = ualbf_dir / "lean4-proofs"
            proofs_dir.mkdir(parents=True, exist_ok=True)

            (proofs_dir / "lean-toolchain").write_text(
                "leanprover/lean4:v4.30.0\n", encoding="utf-8"
            )

            readme = tmp_path / "README.md"
            readme.write_text(
                "Version: <!-- TOOLCHAIN_VERSION_START -->v4.29.0-rc6<!-- TOOLCHAIN_VERSION_END -->\n",
                encoding="utf-8",
            )

            todo = ualbf_dir / "TODO.md"
            todo.write_text(
                "Env: <!-- TOOLCHAIN_ENV_START -->leanprover/lean4:v4.29.0-rc6<!-- TOOLCHAIN_ENV_END -->\n"
                "Version: <!-- TOOLCHAIN_VERSION_START -->v4.29.0-rc6<!-- TOOLCHAIN_VERSION_END -->\n",
                encoding="utf-8",
            )

            export_lean_specs.sync_toolchain_docs(str(ualbf_dir))

            self.assertIn("v4.30.0", readme.read_text(encoding="utf-8"))
            self.assertIn("leanprover/lean4:v4.30.0", todo.read_text(encoding="utf-8"))
            self.assertIn("v4.30.0", todo.read_text(encoding="utf-8"))

    def test_sync_toolchain_docs_rewrites_markers_with_manifest(self):
        import export_lean_specs

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            ualbf_dir = tmp_path / "ualbf-project"
            proofs_dir = ualbf_dir / "lean4-proofs"
            proofs_dir.mkdir(parents=True, exist_ok=True)

            (proofs_dir / "lean-toolchain").write_text(
                "leanprover/lean4:v4.30.0\n", encoding="utf-8"
            )

            readme = tmp_path / "README.md"
            readme.write_text(
                "Version: <!-- TOOLCHAIN_VERSION_START -->v4.29.0-rc6<!-- TOOLCHAIN_VERSION_END -->\n",
                encoding="utf-8",
            )

            todo = ualbf_dir / "TODO.md"
            todo.write_text(
                "Env: <!-- TOOLCHAIN_ENV_START -->leanprover/lean4:v4.29.0-rc6<!-- TOOLCHAIN_ENV_END -->\n"
                "Version: <!-- TOOLCHAIN_VERSION_START -->v4.29.0-rc6<!-- TOOLCHAIN_VERSION_END -->\n",
                encoding="utf-8",
            )

            (tmp_path / "docs_manifest.json").write_text(
                json.dumps(
                    {"README.md": "authoritative", "ualbf-project/TODO.md": "informal"}
                ),
                encoding="utf-8",
            )

            export_lean_specs.sync_toolchain_docs(str(ualbf_dir))

            self.assertIn("v4.30.0", readme.read_text(encoding="utf-8"))
            self.assertIn("leanprover/lean4:v4.30.0", todo.read_text(encoding="utf-8"))
            self.assertIn("v4.30.0", todo.read_text(encoding="utf-8"))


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


def test_pages_workflow_checksums_and_provenance():
    """Verify pages.yml generates deterministic SHA256SUMS and SLSA provenance with least privilege."""
    import re

    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "pages.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # Top-level permissions must remain read-only (contents: read only)
    top_perm_match = re.search(
        r"^permissions:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE
    )
    assert top_perm_match is not None
    top_perm_block = top_perm_match.group(1)
    assert "contents: read" in top_perm_block
    assert "write" not in top_perm_block

    build_idx = content.index("\n  build:\n")
    deploy_idx = content.index("\n  deploy:\n")
    assert build_idx < deploy_idx
    build_block = content[build_idx:deploy_idx]
    deploy_block = content[deploy_idx:]

    # build job must declare least-privilege job-scoped permissions for attestation
    build_perm_match = re.search(
        r"^    permissions:\n((?:      [^\n]+\n)+)", build_block, flags=re.MULTILINE
    )
    assert build_perm_match is not None
    build_perm_block = build_perm_match.group(1)
    assert "contents: read" in build_perm_block
    assert "attestations: write" in build_perm_block
    assert "id-token: write" in build_perm_block
    assert "contents: write" not in build_perm_block
    assert "pages: write" not in build_perm_block

    # SHA256SUMS step must run after bundling main.pdf and before uploading Pages artifact
    copy_pdf_idx = build_block.index('cp "$PAPER_OUT/main.pdf" _site/main.pdf')
    checksum_idx = build_block.index("SHA256SUMS")
    upload_idx = build_block.index("actions/upload-pages-artifact@")
    assert copy_pdf_idx < checksum_idx < upload_idx

    # Deterministic sorted checksum generation excluding SHA256SUMS itself
    assert "LC_ALL=C sort" in build_block
    assert "! -path './SHA256SUMS'" in build_block
    assert "sha256sum" in build_block
    assert "> SHA256SUMS" in build_block

    # SHA-pinned provenance attestation gated on non-PR events
    attest_match = re.search(
        r"- name:[^\n]*Attest[^\n]*\n"
        r"        if: github\.event_name != 'pull_request'\n"
        r"        uses: actions/attest-build-provenance@[0-9a-f]{40}",
        build_block,
    )
    assert attest_match is not None
    attest_block = build_block[attest_match.start() : upload_idx]
    assert "_site/main.pdf" in attest_block
    assert "_site/data/verified-manifests.json" in attest_block
    assert "_site/SHA256SUMS" in attest_block

    # deploy job preserves existing behavior
    assert "needs: build" in deploy_block
    assert "pages: write" in deploy_block
    assert "id-token: write" in deploy_block
    assert "actions/deploy-pages@" in deploy_block


def test_ci_workflow_paper_checksums_and_provenance():
    """Verify ci.yml computes main.pdf.sha256 in read-only core-gating and attests in attest-paper."""
    import re

    repo_root = Path(__file__).resolve().parents[2]
    workflow_path = repo_root / ".github" / "workflows" / "ci.yml"
    content = workflow_path.read_text(encoding="utf-8")

    # Top-level permissions must remain read-only (contents: read only)
    top_perm_match = re.search(
        r"^permissions:\n((?:  [^\n]+\n)+)", content, flags=re.MULTILINE
    )
    assert top_perm_match is not None
    top_perm_block = top_perm_match.group(1)
    assert "contents: read" in top_perm_block
    assert "write" not in top_perm_block

    core_idx = content.index("\n  core-gating:\n")
    attest_idx = content.index("\n  attest-paper:\n")
    build_lib_idx = content.index("\n  build-verification-lib:\n")
    assert core_idx < attest_idx < build_lib_idx
    core_block = content[core_idx:attest_idx]
    attest_block = content[attest_idx:build_lib_idx]

    # core-gating remains read-only and computes + uploads main.pdf and main.pdf.sha256
    assert "permissions:" not in core_block
    assert "write" not in core_block
    assert "sha256sum main.pdf > main.pdf.sha256" in core_block
    assert "name: compiled-paper" in core_block
    assert "main.pdf" in core_block
    assert "main.pdf.sha256" in core_block

    # attest-paper depends on core-gating, skips pull requests, and has least-privilege permissions
    assert "needs: [core-gating]" in attest_block
    assert "if: github.event_name != 'pull_request'" in attest_block
    attest_perm_match = re.search(
        r"^    permissions:\n((?:      [^\n]+\n)+)", attest_block, flags=re.MULTILINE
    )
    assert attest_perm_match is not None
    attest_perm_block = attest_perm_match.group(1)
    assert "contents: read" in attest_perm_block
    assert "attestations: write" in attest_perm_block
    assert "id-token: write" in attest_perm_block
    assert "contents: write" not in attest_perm_block
    assert "pages: write" not in attest_perm_block

    # attest-paper avoids checkout, downloads compiled-paper, verifies checksum, and attests main.pdf
    assert "actions/checkout" not in attest_block
    assert re.search(r"uses: actions/download-artifact@[0-9a-f]{40}", attest_block)
    assert "name: compiled-paper" in attest_block
    assert "sha256sum -c main.pdf.sha256" in attest_block
    assert re.search(
        r"uses: actions/attest-build-provenance@[0-9a-f]{40}", attest_block
    )
    assert "subject-path: main.pdf" in attest_block


@pytest.mark.parametrize(
    "stale_line,expected_rule",
    [
        ("| `types.rs` | `Uint` type alias (u128) |", "stale-u128"),
        ("Critical arithmetic routines—128-bit modular inverses", "stale-128-bit"),
        ("nix build .#checks.${NIX_ARCH}.verus-proofs", "stale-verus-proofs"),
        ("It only considers primes below 250,000.", "stale-250k-prime-limit"),
        ("with exponent 2e ≤ 8 (#565).", "stale-exponent-limit"),
        ("with exponent 2e <= 8.", "stale-exponent-limit"),
        (
            "Every theorem registered in `proof_manifest.json` is proven.",
            "stale-all-theorems-proven",
        ),
        (
            "All manifest theorems are proven in Lean 4.",
            "stale-all-theorems-proven",
        ),
    ],
)
def test_validate_doc_drift_rejects_stale_claims(
    tmp_path, capsys, stale_line, expected_rule
):
    """validate_doc_drift rejects known stale regressions in README.md and TODO.md."""
    readme = tmp_path / "README.md"
    readme.write_text("# Clean README\n", encoding="utf-8")
    todo = tmp_path / "ualbf-project" / "TODO.md"
    todo.parent.mkdir(parents=True, exist_ok=True)
    todo.write_text(f"# Status\n\n{stale_line}\n", encoding="utf-8")

    assert validate_docs.validate_doc_drift(str(tmp_path)) is False
    captured = capsys.readouterr()
    assert expected_rule in captured.err


def test_validate_doc_drift_passes_on_clean_and_real_repo(tmp_path):
    """validate_doc_drift passes on reconciled docs and the live repository."""
    (tmp_path / "README.md").write_text(
        "# UALBF\n512-bit (`U512`) arithmetic and 4 active Nix checks.\n",
        encoding="utf-8",
    )
    todo = tmp_path / "ualbf-project" / "TODO.md"
    todo.parent.mkdir(parents=True, exist_ok=True)
    todo.write_text(
        "90 of 92 theorems are proven and 2 are conjectural.\n",
        encoding="utf-8",
    )
    assert validate_docs.validate_doc_drift(str(tmp_path)) is True

    real_repo_root = os.path.dirname(project_root)
    assert validate_docs.validate_doc_drift(real_repo_root) is True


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


def test_validate_site_internal_links_detects_broken_and_accepts_valid(
    tmp_path, capsys
):
    """validate_site_internal_links rejects broken withBase/href routes and passes on real repo."""
    pages_dir = tmp_path / "site" / "src" / "pages"
    pages_dir.mkdir(parents=True, exist_ok=True)
    (pages_dir / "index.astro").write_text(
        '<a href={withBase("/bounds/")}>Bounds</a>\n'
        '<a href={withBase("/missing-route/")}>Broken</a>\n',
        encoding="utf-8",
    )
    (pages_dir / "bounds.astro").write_text("<h1>Bounds</h1>\n", encoding="utf-8")

    assert validate_docs.validate_site_internal_links(str(tmp_path)) is False
    captured = capsys.readouterr()
    assert "/missing-route/" in captured.err

    # Fix broken link and verify pass
    (pages_dir / "index.astro").write_text(
        '<a href={withBase("/bounds/")}>Bounds</a>\n'
        '<a href={withBase("/main.pdf")}>Paper</a>\n',
        encoding="utf-8",
    )
    assert validate_docs.validate_site_internal_links(str(tmp_path)) is True

    real_repo_root = os.path.dirname(project_root)
    assert validate_docs.validate_site_internal_links(real_repo_root) is True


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


def test_validate_nix_checks_alignment_rejects_bogus_and_passes_valid(tmp_path, capsys):
    """validate_nix_checks_alignment rejects unknown checks in README/AGENTS and passes on valid & live repo."""
    flake_text = """
{
  outputs = { self, nixpkgs }: {
    checks = {
      # comment with bogus = { };
      formatting = pkgs.stdenv.mkDerivation {
        buildPhase = ''
          echo "hello { not_a_check = 1; }"
        '';
      };
      warnings = leanPkg;
      rust-literals = pkgs.stdenv.mkDerivation {
        pname = "rust-literals-check";
      };
      latex-paper = pkgs.stdenv.mkDerivation {
        pname = "latex-paper-check";
      };
    };
  };
}
"""
    (tmp_path / "flake.nix").write_text(flake_text, encoding="utf-8")
    (tmp_path / "README.md").write_text(
        "nix build .#checks.${NIX_ARCH}.formatting\n"
        "nix build .#checks.${NIX_ARCH}.bogus-check\n",
        encoding="utf-8",
    )
    (tmp_path / "AGENTS.md").write_text(
        "nix eval .#checks.aarch64-darwin\n"
        "See checks.formatting and checks.rust-literals.\n",
        encoding="utf-8",
    )

    assert validate_docs.validate_nix_checks_alignment(str(tmp_path)) is False
    err = capsys.readouterr().err
    assert "bogus-check" in err
    assert "README.md:2" in err

    # Fix README.md and introduce bogus short check in AGENTS.md
    (tmp_path / "README.md").write_text(
        "nix build .#checks.${NIX_ARCH}.formatting\n"
        "nix build .#checks.${NIX_ARCH}.warnings\n",
        encoding="utf-8",
    )
    (tmp_path / "AGENTS.md").write_text(
        "See checks.nonexistent-gate in CI.\n",
        encoding="utf-8",
    )
    assert validate_docs.validate_nix_checks_alignment(str(tmp_path)) is False
    err = capsys.readouterr().err
    assert "nonexistent-gate" in err
    assert "AGENTS.md:1" in err

    # Fix AGENTS.md and confirm pass
    (tmp_path / "AGENTS.md").write_text(
        "nix eval .#checks.aarch64-darwin\n"
        "See checks.formatting and checks.rust-literals.\n",
        encoding="utf-8",
    )
    assert validate_docs.validate_nix_checks_alignment(str(tmp_path)) is True

    # Confirm live repository passes
    real_repo_root = os.path.dirname(project_root)
    assert validate_docs.validate_nix_checks_alignment(real_repo_root) is True


def test_validate_dashboard_cli_flags_rejects_missing_and_passes_complete(
    tmp_path, capsys
):
    """validate_dashboard_cli_flags rejects undocumented parse_args flags and passes on live repo."""
    cli_dir = tmp_path / "ualbf-project" / "dashboard"
    cli_dir.mkdir(parents=True, exist_ok=True)
    (cli_dir / "cli.py").write_text(
        "import argparse\n"
        "def parse_args(argv=None):\n"
        "    p = argparse.ArgumentParser()\n"
        "    p.add_argument('--headless', action='store_true')\n"
        "    p.add_argument('--threads', type=int)\n"
        "    p.add_argument('--signing-key-path', type=str)\n"
        "    return p.parse_args(argv)\n",
        encoding="utf-8",
    )
    (tmp_path / "README.md").write_text(
        "Run `python3 run_gui.py --headless --threads 4`.\n",
        encoding="utf-8",
    )

    assert validate_docs.validate_dashboard_cli_flags(str(tmp_path)) is False
    err = capsys.readouterr().err
    assert "--signing-key-path" in err

    # Document the missing flag
    (tmp_path / "README.md").write_text(
        "Run `python3 run_gui.py --headless --threads 4 --signing-key-path key.hex`.\n",
        encoding="utf-8",
    )
    assert validate_docs.validate_dashboard_cli_flags(str(tmp_path)) is True

    # Also works when parse_args is defined directly in run_gui.py
    rust_dir = tmp_path / "ualbf-project" / "rust-engine"
    rust_dir.mkdir(parents=True, exist_ok=True)
    (rust_dir / "run_gui.py").write_text(
        "import argparse\n"
        "def parse_args():\n"
        "    p = argparse.ArgumentParser()\n"
        "    p.add_argument('--undocumented-flag', action='store_true')\n"
        "    return p.parse_args()\n",
        encoding="utf-8",
    )
    assert validate_docs.validate_dashboard_cli_flags(str(tmp_path)) is False
    assert "--undocumented-flag" in capsys.readouterr().err

    # Confirm live repository passes
    real_repo_root = os.path.dirname(project_root)
    assert validate_docs.validate_dashboard_cli_flags(real_repo_root) is True


def test_validate_active_file_indices_detects_missing_and_stale(tmp_path, capsys):
    """validate_active_file_indices detects unindexed on-disk files and stale index entries."""
    lean_dir = tmp_path / "ualbf-project" / "lean4-proofs"
    (lean_dir / "UALBF" / "Engine").mkdir(parents=True, exist_ok=True)
    (lean_dir / "UALBF.lean").write_text("-- root\n", encoding="utf-8")
    (lean_dir / "UALBF" / "Engine" / "Obstruction.lean").write_text(
        "-- obstruction\n", encoding="utf-8"
    )
    # Excluded .lake build file should be ignored
    lake_dir = lean_dir / ".lake" / "packages"
    lake_dir.mkdir(parents=True, exist_ok=True)
    (lake_dir / "Ignored.lean").write_text("-- ignored\n", encoding="utf-8")

    (lean_dir / "README.md").write_text(
        "# Lean\n\n## Active Proof Files Index\n\n- `UALBF.lean`\n",
        encoding="utf-8",
    )

    rust_dir = tmp_path / "ualbf-project" / "rust-engine"
    (rust_dir / "src").mkdir(parents=True, exist_ok=True)
    (rust_dir / "tests").mkdir(parents=True, exist_ok=True)
    (rust_dir / "src" / "main.rs").write_text("fn main() {}\n", encoding="utf-8")
    (rust_dir / "tests" / "build_script_tests.rs").write_text(
        "// test\n", encoding="utf-8"
    )
    (rust_dir / "README.md").write_text(
        "# Rust\n\n## Active Source Files Index\n\n"
        "- `src/main.rs`\n"
        "- `build_script_tests.rs`\n",
        encoding="utf-8",
    )

    assert validate_docs.validate_active_file_indices(str(tmp_path)) is False
    err = capsys.readouterr().err
    assert "UALBF/Engine/Obstruction.lean" in err
    assert "tests/build_script_tests.rs" in err
    assert "build_script_tests.rs" in err
    assert "Ignored.lean" not in err

    # Fix both README indices
    (lean_dir / "README.md").write_text(
        "# Lean\n\n## Active Proof Files Index\n\n"
        "- `UALBF.lean`\n"
        "- `UALBF/Engine/Obstruction.lean`\n",
        encoding="utf-8",
    )
    (rust_dir / "README.md").write_text(
        "# Rust\n\n## Active Source Files Index\n\n"
        "- `src/main.rs`\n"
        "- `tests/build_script_tests.rs`\n",
        encoding="utf-8",
    )
    assert validate_docs.validate_active_file_indices(str(tmp_path)) is True

    # Confirm live repository passes
    real_repo_root = os.path.dirname(project_root)
    assert validate_docs.validate_active_file_indices(real_repo_root) is True


@pytest.mark.parametrize(
    "rel_path,stale_line,expected_rule",
    [
        (
            "README.md",
            "Run nix build .#checks.${NIX_ARCH}.verus-proofs",
            "removed-verus-proofs",
        ),
        (
            ".github/actions/setup-nix/action.yml",
            "description: Role name (e.g., core-gating, verify-verus)",
            "removed-verify-verus",
        ),
        (
            "ualbf-project/rust-engine/README.md",
            "Active pruning includes cdg_forced_cascade.",
            "removed-cdg-forced-cascade",
        ),
    ],
)
def test_validate_removed_identifiers_rejects_and_allows_historical_notes(
    tmp_path, capsys, rel_path, stale_line, expected_rule
):
    """validate_removed_identifiers rejects removed identifiers unless inside explicit historical notes."""
    target = tmp_path / rel_path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(f"{stale_line}\n", encoding="utf-8")

    assert validate_docs.validate_removed_identifiers(str(tmp_path)) is False
    err = capsys.readouterr().err
    assert expected_rule in err

    # Marking the line as an explicit historical note is allowed
    target.write_text(f"Historical note: {stale_line}\n", encoding="utf-8")
    assert validate_docs.validate_removed_identifiers(str(tmp_path)) is True

    # Confirm live repository passes
    real_repo_root = os.path.dirname(project_root)
    assert validate_docs.validate_removed_identifiers(real_repo_root) is True


if __name__ == "__main__":
    unittest.main()
