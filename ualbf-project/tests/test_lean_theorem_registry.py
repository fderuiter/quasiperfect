"""Unit tests for Lean attribute-driven theorem registry loading."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from auditor_lib import manifest_lean
from cert_lib import schema


def test_load_theorem_registries_from_manifest(tmp_path: Path) -> None:
    """schema.load_theorem_registries loads proven/conjectural sets from proof_manifest.json."""
    manifest_path = tmp_path / "proof_manifest.json"
    manifest_path.write_text(
        json.dumps(
            {
                "theorems": [
                    {"name": "UALBF.b", "status": "proven"},
                    {"name": "UALBF.a", "status": "proven"},
                    {"name": "UALBF.c", "status": "conjectural"},
                ]
            }
        ),
        encoding="utf-8",
    )

    core, conjectural = schema.load_theorem_registries(str(manifest_path))
    assert core == ["UALBF.b", "UALBF.a"]
    assert conjectural == ["UALBF.c"]
    assert not schema.ALLOWED_AXIOMS


def test_query_lean_theorem_registries_returns_none_without_olean(
    tmp_path: Path,
) -> None:
    """When UALBF.olean has not been built, query_lean_theorem_registries returns None."""
    failures: list[tuple[str, str | None]] = []

    def _record(category: str, detail: str | None = None) -> None:
        failures.append((category, detail))

    result = manifest_lean.query_lean_theorem_registries(
        cwd=str(tmp_path),
        record_failure=_record,
        repo_root=str(tmp_path),
    )
    assert result is None
    assert failures == []


def test_query_lean_theorem_registries_parses_json_payload(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """query_lean_theorem_registries parses core and conjectural theorem lists from lake env lean."""
    lean_dir = tmp_path / "lean4-proofs"
    olean = lean_dir / ".lake" / "build" / "lib" / "lean" / "UALBF.olean"
    olean.parent.mkdir(parents=True)
    olean.write_bytes(b"stub")

    script = tmp_path / "scripts" / "query_lean_theorems.lean"
    script.parent.mkdir(parents=True)
    script.write_text("-- stub\n", encoding="utf-8")

    payload = json.dumps(
        {
            "core_theorems": ["UALBF.a", "UALBF.z"],
            "conjectural_theorems": ["UALBF.conj"],
        }
    )

    def _fake_run(
        *_args: object, **_kwargs: object
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.CompletedProcess(
            args=["lake", "env", "lean", str(script)],
            returncode=0,
            stdout=f"warning: unrelated line\n{payload}\n",
            stderr="",
        )

    monkeypatch.setattr(subprocess, "run", _fake_run)

    failures: list[tuple[str, str | None]] = []

    def _record(category: str, detail: str | None = None) -> None:
        failures.append((category, detail))

    result = manifest_lean.query_lean_theorem_registries(
        cwd=str(lean_dir),
        record_failure=_record,
        repo_root=str(tmp_path),
    )
    assert failures == []
    assert result == (["UALBF.a", "UALBF.z"], ["UALBF.conj"])
