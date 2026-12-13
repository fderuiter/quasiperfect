"""Unit tests for scripts/refresh_tcb_hashes.py."""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import pytest

PROJECT_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = PROJECT_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import refresh_tcb_hashes  # noqa: E402


def test_refresh_tcb_hashes_writes_tcb_manifest_without_touching_proof_manifest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    proof_manifest_path = tmp_path / "proof_manifest.json"
    original_proof_manifest = json.dumps({"theorems": []}) + "\n"
    proof_manifest_path.write_text(original_proof_manifest, encoding="utf-8")

    def fake_populate_tcb_files(manifest: dict[str, Any], repo_root: str) -> None:
        assert repo_root == str(tmp_path)
        manifest["tcb_files"] = [{"file": "rust-engine/build.rs", "checksum": "abc"}]

    def fake_compute_tcb_hashes(manifest: dict[str, Any], repo_root: str) -> None:
        assert repo_root == str(tmp_path)
        manifest["verified_logic_hash"] = "1" * 64
        manifest["verified_extension_hash"] = "2" * 64

    monkeypatch.setattr(refresh_tcb_hashes, "PROJECT_ROOT", tmp_path)
    monkeypatch.setattr(
        refresh_tcb_hashes, "_populate_tcb_files", fake_populate_tcb_files
    )
    monkeypatch.setattr(
        refresh_tcb_hashes, "_compute_tcb_hashes", fake_compute_tcb_hashes
    )

    assert refresh_tcb_hashes.main() == 0

    # proof_manifest.json must remain byte-for-byte untouched
    assert proof_manifest_path.read_text(encoding="utf-8") == original_proof_manifest

    tcb_manifest_path = tmp_path / "tcb_manifest.json"
    tcb_manifest = json.loads(tcb_manifest_path.read_text(encoding="utf-8"))
    assert tcb_manifest["verified_logic_hash"] == "1" * 64
    assert tcb_manifest["verified_extension_hash"] == "2" * 64
    assert tcb_manifest["tcb_files"] == [
        {"file": "rust-engine/build.rs", "checksum": "abc"}
    ]


def test_refresh_tcb_hashes_raises_when_logic_hash_missing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def fake_populate_tcb_files(manifest: dict[str, Any], repo_root: str) -> None:
        manifest["tcb_files"] = []

    def fake_compute_tcb_hashes(manifest: dict[str, Any], repo_root: str) -> None:
        manifest["verified_logic_hash"] = ""

    monkeypatch.setattr(refresh_tcb_hashes, "PROJECT_ROOT", tmp_path)
    monkeypatch.setattr(
        refresh_tcb_hashes, "_populate_tcb_files", fake_populate_tcb_files
    )
    monkeypatch.setattr(
        refresh_tcb_hashes, "_compute_tcb_hashes", fake_compute_tcb_hashes
    )

    with pytest.raises(RuntimeError, match="Failed to compute verified_logic_hash"):
        refresh_tcb_hashes.main()
