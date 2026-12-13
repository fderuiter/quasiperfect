"""Shared pytest fixtures for isolated temporary workspace sandboxes."""

from __future__ import annotations

import os
import shutil
from dataclasses import dataclass
from pathlib import Path

import pytest


@dataclass
class IsolatedWorkspace:
    """An isolated copy of the repository workspace backed by pytest's tmp_path."""

    root: Path
    project_dir: Path
    cargo_target_dir: Path

    def env(self, extra: dict[str, str] | None = None) -> dict[str, str]:
        """Return an environment dict configured with an isolated CARGO_TARGET_DIR."""
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = str(self.cargo_target_dir)
        if extra:
            env.update(extra)
        return env


def _copy_writable_file(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)


def _copy_tree_writable(src: Path, dst: Path, ignore_names: set[str]) -> None:
    if not src.is_dir():
        return
    for root, dirs, files in os.walk(src):
        dirs[:] = [d for d in dirs if d not in ignore_names]
        rel_root = Path(root).relative_to(src)
        target_dir = dst / rel_root
        target_dir.mkdir(parents=True, exist_ok=True)
        for fname in files:
            if fname in ignore_names or fname.endswith(".pyc"):
                continue
            src_file = Path(root) / fname
            if src_file.is_file():
                _copy_writable_file(src_file, target_dir / fname)


def create_isolated_workspace(tmp_path: Path) -> IsolatedWorkspace:
    """Build an isolated workspace copy under tmp_path with an isolated CARGO_TARGET_DIR."""
    real_project_dir = Path(__file__).resolve().parent.parent
    real_monorepo_root = real_project_dir.parent

    ws_root = tmp_path / "workspace"
    ws_project = ws_root / "ualbf-project"
    ws_project.mkdir(parents=True, exist_ok=True)

    # Copy top-level monorepo files (manifests, README, config)
    for item in real_monorepo_root.iterdir():
        if item.is_file():
            _copy_writable_file(item, ws_root / item.name)

    # Copy docs/assets so spec-sync checks can verify SVG assets in isolation
    src_docs_assets = real_monorepo_root / "docs" / "assets"
    if src_docs_assets.is_dir():
        _copy_tree_writable(src_docs_assets, ws_root / "docs" / "assets", set())

    # Copy root Search/ writable for spec export and symlink read-only root Lean targets
    src_search = real_monorepo_root / "Search"
    if src_search.is_dir():
        _copy_tree_writable(src_search, ws_root / "Search", set())
    for ro_lean_dir in ("NumberTheory", "Quasiperfect", "QuasiperfectCerts"):
        src_lean_target = real_monorepo_root / ro_lean_dir
        if src_lean_target.is_dir():
            os.symlink(src_lean_target, ws_root / ro_lean_dir)

    # Copy top-level files inside ualbf-project
    for item in real_project_dir.iterdir():
        if item.is_file():
            _copy_writable_file(item, ws_project / item.name)

    # Copy mutable source/script directories
    common_ignore = {"__pycache__", ".pytest_cache", ".mypy_cache", "target", ".git"}
    for subdir in ("scripts", "rust-engine", "verification-lib", "paper"):
        src_sub = real_project_dir / subdir
        if src_sub.is_dir():
            _copy_tree_writable(src_sub, ws_project / subdir, common_ignore)

    # Copy lean4-proofs sources while symlinking large read-only .lake/packages if present
    src_lean = real_project_dir / "lean4-proofs"
    dst_lean = ws_project / "lean4-proofs"
    if src_lean.is_dir():
        _copy_tree_writable(src_lean, dst_lean, common_ignore | {".lake"})
        src_lake_pkgs = src_lean / ".lake" / "packages"
        if src_lake_pkgs.is_dir():
            dst_lake = dst_lean / ".lake"
            dst_lake.mkdir(parents=True, exist_ok=True)
            os.symlink(src_lake_pkgs, dst_lake / "packages")

    # Symlink read-only directories when safe
    for ro_dir in (
        "dashboard",
        "auditor_lib",
        "cert_lib",
        "verifier_lib",
        "docs_validation_lib",
        "spec_export_lib",
        "metadata_lib",
    ):
        src_ro = real_project_dir / ro_dir
        if src_ro.is_dir():
            os.symlink(src_ro, ws_project / ro_dir)

    cargo_target_dir = tmp_path / "cargo-target"
    cargo_target_dir.mkdir(parents=True, exist_ok=True)

    return IsolatedWorkspace(
        root=ws_root,
        project_dir=ws_project,
        cargo_target_dir=cargo_target_dir,
    )


@pytest.fixture
def isolated_workspace(tmp_path: Path) -> IsolatedWorkspace:
    """Provide an isolated temporary copy of the repository workspace."""
    return create_isolated_workspace(tmp_path)
