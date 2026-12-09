"""Unit tests for documentation alignment, drift, and auditor checks (docs_validation_lib.alignment)."""

import io
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import pytest
from test_doc_cli_and_pr_classify import _setup_mock_repo

import validate_docs

project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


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
                "name": "UALBF.Engine.CyclotomicGraph.zsigmondy_forced_exclusion",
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
        "We rely on UALBF.Engine.CyclotomicGraph.zsigmondy_forced_exclusion in our proofs.\n",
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
        (
            "│  │  (UALBF lib)        │  → libualbf_engine.a     │     │",
            "stale-libualbf-engine",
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
        (
            "AGENTS.md",
            "Run pytest on tests/test_verify_cert.py.",
            "removed-test-verify-cert",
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


def test_validate_doc_drift_checks_agents_md(tmp_path, capsys):
    """validate_doc_drift also inspects AGENTS.md for stale claims."""
    (tmp_path / "AGENTS.md").write_text(
        "# Guide\nRun nix build .#checks.${NIX_ARCH}.verus-proofs\n",
        encoding="utf-8",
    )
    assert validate_docs.validate_doc_drift(str(tmp_path)) is False
    assert "stale-verus-proofs" in capsys.readouterr().err


def test_validate_agents_guide_parity_pass_and_failure_cases(tmp_path, capsys):
    """validate_agents_guide_parity catches missing Makefile targets, pre-commit hooks, and CI gates."""
    makefile = tmp_path / "ualbf-project" / "Makefile"
    makefile.parent.mkdir(parents=True, exist_ok=True)
    makefile.write_text(
        "check: check-core check-python check-paper site-check ## Combined\n",
        encoding="utf-8",
    )

    pre_commit = tmp_path / ".pre-commit-config.yaml"
    pre_commit.write_text(
        "repos:\n"
        "  - repo: local\n"
        "    hooks:\n"
        "      - id: frontend-biome\n"
        "      - id: frontend-typecheck\n",
        encoding="utf-8",
    )

    ci_yml = tmp_path / ".github" / "workflows" / "ci.yml"
    ci_yml.parent.mkdir(parents=True, exist_ok=True)
    ci_yml.write_text(
        "jobs:\n"
        "  detect-changes:\n"
        "    steps:\n"
        "      - run: python3 ualbf-project/scripts/classify_ci_paths.py\n"
        "  verify-rust-release-tests:\n"
        "    steps:\n"
        "      - run: ./target/release/ualbf_engine --emit-proof-tree-bundle 10000000000 b\n"
        "      - run: python3 verify_cert.py --proof-tree-bundle b\n"
        "      - run: lake build UALBF.Certificate.Bound10Cert\n"
        "      - run: python3 ../scripts/check_cert_axioms.py\n"
        "  verify-frontend:\n"
        "    steps:\n"
        "      - run: nix build .#checks.${NIX_ARCH}.site\n"
        "      - run: echo update siteNpmDepsHash\n"
        "      - run: nix build .#checks.${NIX_ARCH}.frontend-static\n",
        encoding="utf-8",
    )

    agents = tmp_path / "AGENTS.md"
    # Missing site-check, frontend-typecheck, classify_ci_paths.py, Bound10Cert, check_cert_axioms.py,
    # checks.${NIX_ARCH}.site, siteNpmDepsHash
    agents.write_text(
        "# Guide\n"
        "Targets: check-core, check-python, check-paper.\n"
        "Hooks: frontend-biome.\n"
        "CI: --emit-proof-tree-bundle --proof-tree-bundle checks.${NIX_ARCH}.frontend-static\n",
        encoding="utf-8",
    )

    assert validate_docs.validate_agents_guide_parity(str(tmp_path)) is False
    err = capsys.readouterr().err
    assert "site-check" in err
    assert "frontend-typecheck" in err
    assert "classify_ci_paths.py" in err
    assert "UALBF.Certificate.Bound10Cert" in err
    assert "check_cert_axioms.py" in err
    assert "checks.${NIX_ARCH}.site" in err
    assert "siteNpmDepsHash" in err

    # Add all missing structured tokens and confirm pass
    agents.write_text(
        "# Guide\n"
        "Targets: check-core, check-python, check-paper, site-check.\n"
        "Hooks: frontend-biome, frontend-typecheck.\n"
        "CI: classify_ci_paths.py --emit-proof-tree-bundle --proof-tree-bundle "
        "UALBF.Certificate.Bound10Cert check_cert_axioms.py "
        "checks.${NIX_ARCH}.site checks.${NIX_ARCH}.frontend-static siteNpmDepsHash\n",
        encoding="utf-8",
    )
    assert validate_docs.validate_agents_guide_parity(str(tmp_path)) is True

    # Confirm live repository passes (from both monorepo root and ualbf-project)
    real_repo_root = os.path.dirname(project_root)
    assert validate_docs.validate_agents_guide_parity(real_repo_root) is True
    assert validate_docs.validate_agents_guide_parity(project_root) is True


if __name__ == "__main__":
    unittest.main()
