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


def test_refresh_tcb_hashes_two_pass_flow(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    manifest_path = tmp_path / "proof_manifest.json"
    manifest_path.write_text(
        json.dumps(
            {
                "theorems": [
                    {
                        "name": "UALBF.demo",
                        "file": "UALBF.lean",
                        "status": "proven",
                        "checksum": "stale",
                    }
                ],
                "verified_logic_hash": "old",
                "tcb_files": [],
            }
        )
        + "\n",
        encoding="utf-8",
    )

    observed_disk_hashes: list[str] = []

    def fake_populate_bindings(
        manifest: dict[str, Any],
        repo_root: str,
        cwd: str,
        record_failure: Any,
    ) -> None:
        assert repo_root == str(tmp_path)
        assert cwd == str(tmp_path)
        manifest["cross_language_bindings"] = [{"name": "ok"}]

    def fake_populate_proof_files(manifest: dict[str, Any], repo_root: str) -> None:
        assert repo_root == str(tmp_path)
        manifest["proof_files"] = [{"file": "UALBF.lean", "checksum": "def"}]

    def fake_populate_tcb_files(manifest: dict[str, Any], repo_root: str) -> None:
        assert repo_root == str(tmp_path)
        manifest["tcb_files"] = [{"file": "rust-engine/build.rs", "checksum": "abc"}]

    def fake_compute_tcb_hashes(manifest: dict[str, Any], repo_root: str) -> None:
        assert repo_root == str(tmp_path)
        on_disk = json.loads(manifest_path.read_text(encoding="utf-8"))
        observed_disk_hashes.append(on_disk["verified_logic_hash"])
        manifest["verified_logic_hash"] = "1" * 64
        manifest["verified_extension_hash"] = "2" * 64

    monkeypatch.setattr(refresh_tcb_hashes, "PROJECT_ROOT", tmp_path)
    monkeypatch.setattr(
        refresh_tcb_hashes, "_populate_bindings", fake_populate_bindings
    )
    monkeypatch.setattr(
        refresh_tcb_hashes, "_populate_proof_files", fake_populate_proof_files
    )
    monkeypatch.setattr(
        refresh_tcb_hashes, "_populate_tcb_files", fake_populate_tcb_files
    )
    monkeypatch.setattr(
        refresh_tcb_hashes, "_compute_tcb_hashes", fake_compute_tcb_hashes
    )

    assert refresh_tcb_hashes.main() == 0
    assert observed_disk_hashes == ["0" * 64]

    final_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert final_manifest["verified_logic_hash"] == "1" * 64
    assert final_manifest["verified_extension_hash"] == "2" * 64
    assert final_manifest["proof_files"] == [{"file": "UALBF.lean", "checksum": "def"}]
    assert final_manifest["theorems"][0]["checksum"] == "def"
    assert final_manifest["tcb_files"] == [
        {"file": "rust-engine/build.rs", "checksum": "abc"}
    ]


def test_refresh_tcb_hashes_raises_on_binding_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    manifest_path = tmp_path / "proof_manifest.json"
    manifest_path.write_text(json.dumps({"theorems": []}) + "\n", encoding="utf-8")

    def fake_populate_bindings(
        manifest: dict[str, Any],
        repo_root: str,
        cwd: str,
        record_failure: Any,
    ) -> None:
        record_failure("missing_binding", "dummy")

    monkeypatch.setattr(refresh_tcb_hashes, "PROJECT_ROOT", tmp_path)
    monkeypatch.setattr(
        refresh_tcb_hashes, "_populate_bindings", fake_populate_bindings
    )

    with pytest.raises(RuntimeError, match="Binding refresh failed"):
        refresh_tcb_hashes.main()
