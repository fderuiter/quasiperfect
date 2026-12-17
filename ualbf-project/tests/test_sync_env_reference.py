"""Unit tests for scripts/sync_env_reference.py."""

from __future__ import annotations

import json
import shutil
from pathlib import Path

import sync_env_reference

REPO_ROOT = Path(__file__).resolve().parents[2]
SCHEMA_PATH = REPO_ROOT / "env_manifest.schema.json"


def _write_sample_manifest(path: Path) -> None:
    payload = {
        "SAMPLE_FLAG": {
            "type": "boolean",
            "default": False,
            "allowed_values": ["0", "1"],
            "status": "active",
            "description": "Sample active flag.",
        },
        "OLD_BYPASS": {
            "type": "boolean",
            "default": None,
            "allowed_values": None,
            "status": "deprecated",
            "description": "Deprecated bypass flag.",
        },
    }
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def test_live_repo_check_passes() -> None:
    assert sync_env_reference.main(["--check"]) == 0


def test_write_and_check_roundtrip(tmp_path: Path) -> None:
    manifest_path = tmp_path / "env_manifest.json"
    schema_path = tmp_path / "env_manifest.schema.json"
    output_path = tmp_path / "ENV_REFERENCE.md"

    _write_sample_manifest(manifest_path)
    shutil.copy2(SCHEMA_PATH, schema_path)

    rc_write = sync_env_reference.main(
        [
            "--write",
            "--manifest",
            str(manifest_path),
            "--schema",
            str(schema_path),
            "--output",
            str(output_path),
        ]
    )
    assert rc_write == 0
    assert output_path.is_file()
    content = output_path.read_text(encoding="utf-8")
    assert "`SAMPLE_FLAG`" in content
    assert "`OLD_BYPASS`" in content
    assert "make sync-env-reference" in content

    rc_check = sync_env_reference.main(
        [
            "--check",
            "--manifest",
            str(manifest_path),
            "--schema",
            str(schema_path),
            "--output",
            str(output_path),
        ]
    )
    assert rc_check == 0


def test_check_fails_on_markdown_drift(tmp_path: Path, capsys) -> None:
    manifest_path = tmp_path / "env_manifest.json"
    schema_path = tmp_path / "env_manifest.schema.json"
    output_path = tmp_path / "ENV_REFERENCE.md"

    _write_sample_manifest(manifest_path)
    shutil.copy2(SCHEMA_PATH, schema_path)

    assert (
        sync_env_reference.main(
            [
                "--manifest",
                str(manifest_path),
                "--schema",
                str(schema_path),
                "--output",
                str(output_path),
            ]
        )
        == 0
    )

    output_path.write_text(
        output_path.read_text(encoding="utf-8") + "\n<!-- drift -->\n",
        encoding="utf-8",
    )

    rc = sync_env_reference.main(
        [
            "--check",
            "--manifest",
            str(manifest_path),
            "--schema",
            str(schema_path),
            "--output",
            str(output_path),
        ]
    )
    assert rc == 1
    err = capsys.readouterr().err
    assert "out of sync" in err
    assert "make sync-env-reference" in err


def test_check_fails_when_output_missing(tmp_path: Path, capsys) -> None:
    manifest_path = tmp_path / "env_manifest.json"
    schema_path = tmp_path / "env_manifest.schema.json"
    output_path = tmp_path / "missing_ENV_REFERENCE.md"

    _write_sample_manifest(manifest_path)
    shutil.copy2(SCHEMA_PATH, schema_path)

    rc = sync_env_reference.main(
        [
            "--check",
            "--manifest",
            str(manifest_path),
            "--schema",
            str(schema_path),
            "--output",
            str(output_path),
        ]
    )
    assert rc == 1
    assert "does not exist" in capsys.readouterr().err


def test_fails_closed_on_schema_violation(tmp_path: Path, capsys) -> None:
    manifest_path = tmp_path / "env_manifest.json"
    schema_path = tmp_path / "env_manifest.schema.json"
    output_path = tmp_path / "ENV_REFERENCE.md"

    manifest_path.write_text(
        json.dumps(
            {
                "BAD_VAR": {
                    "type": "not_a_real_type",
                    "default": None,
                    "status": "active",
                    "description": "Invalid type.",
                }
            }
        ),
        encoding="utf-8",
    )
    shutil.copy2(SCHEMA_PATH, schema_path)

    rc = sync_env_reference.main(
        [
            "--check",
            "--manifest",
            str(manifest_path),
            "--schema",
            str(schema_path),
            "--output",
            str(output_path),
        ]
    )
    assert rc == 1
    assert "Failed to validate" in capsys.readouterr().err
