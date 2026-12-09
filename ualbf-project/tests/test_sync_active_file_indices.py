"""Tests for scripts/sync_active_file_indices.py."""

from __future__ import annotations

import importlib.util
from pathlib import Path
from types import ModuleType

PROJECT_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = PROJECT_ROOT.parent
SCRIPT_PATH = PROJECT_ROOT / "scripts" / "sync_active_file_indices.py"


def _load_script_module() -> ModuleType:
    spec = importlib.util.spec_from_file_location(
        "sync_active_file_indices", SCRIPT_PATH
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


sync_script = _load_script_module()


def test_sync_active_file_indices_updates_and_preserves_prose(tmp_path: Path) -> None:
    """Syncing rewrites only the bullet list in alphabetical order and preserves surrounding text."""
    rust_dir = tmp_path / "ualbf-project" / "rust-engine"
    (rust_dir / "src" / "dfs_tree").mkdir(parents=True)
    (rust_dir / "src" / "main.rs").write_text("fn main() {}\n", encoding="utf-8")
    (rust_dir / "src" / "dfs_tree" / "mod.rs").write_text(
        "pub mod proof_tree;\n", encoding="utf-8"
    )
    (rust_dir / "build.rs").write_text("fn main() {}\n", encoding="utf-8")

    readme = rust_dir / "README.md"
    readme.write_text(
        "# Rust Engine\n\n"
        "Intro prose.\n\n"
        "## Active Source Files Index\n\n"
        "Index intro.\n\n"
        "- `src/main.rs`\n"
        "- `src/stale.rs`\n\n"
        "## Footer\n\n"
        "Footer text.\n",
        encoding="utf-8",
    )

    assert sync_script.main(["--check", "--repo-root", str(tmp_path)]) == 1
    assert sync_script.main(["--repo-root", str(tmp_path)]) == 0
    assert sync_script.main(["--check", "--repo-root", str(tmp_path)]) == 0

    expected = (
        "# Rust Engine\n\n"
        "Intro prose.\n\n"
        "## Active Source Files Index\n\n"
        "Index intro.\n\n"
        "- `build.rs`\n"
        "- `src/dfs_tree/mod.rs`\n"
        "- `src/main.rs`\n\n"
        "## Footer\n\n"
        "Footer text.\n"
    )
    assert readme.read_text(encoding="utf-8") == expected

    # Idempotent on second run
    assert sync_script.main(["--repo-root", str(tmp_path)]) == 0
    assert readme.read_text(encoding="utf-8") == expected


def test_live_repository_active_file_indices_in_sync() -> None:
    """The live repository passes sync_active_file_indices --check."""
    assert sync_script.main(["--check", "--repo-root", str(REPO_ROOT)]) == 0
