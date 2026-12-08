"""Tests for standard argparse CLI behavior across Python UALBF tools."""

import os
import subprocess
import sys
import pytest

import auditor
import verify_metadata

PROJECT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


@pytest.mark.parametrize(
    "script_name,expected_desc_fragment",
    [
        ("auditor.py", "proof_manifest.json"),
        ("verify_metadata.py", "metadata"),
        ("verify_cert.py", "Certificate"),
    ],
)
@pytest.mark.parametrize("flag", ["--help", "-h"])
def test_python_cli_help_zero_side_effects(
    tmp_path, script_name, expected_desc_fragment, flag
):
    script_path = os.path.join(PROJECT_DIR, script_name)
    proc = subprocess.run(
        [sys.executable, script_path, flag],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"{script_name} {flag} failed: {proc.stderr}"
    assert "usage:" in proc.stdout.lower()
    assert expected_desc_fragment.lower() in proc.stdout.lower()
    assert list(tmp_path.iterdir()) == [], f"{script_name} {flag} created files"


@pytest.mark.parametrize(
    "script_name",
    ["auditor.py", "verify_metadata.py", "verify_cert.py"],
)
def test_python_cli_version_zero_side_effects(tmp_path, script_name):
    script_path = os.path.join(PROJECT_DIR, script_name)
    proc = subprocess.run(
        [sys.executable, script_path, "--version"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"{script_name} --version failed: {proc.stderr}"
    assert script_name in proc.stdout
    assert "0.1.0" in proc.stdout
    assert list(tmp_path.iterdir()) == [], f"{script_name} --version created files"


@pytest.mark.parametrize(
    "script_name",
    ["auditor.py", "verify_metadata.py", "verify_cert.py"],
)
def test_python_cli_rejects_unknown_flag(tmp_path, script_name):
    script_path = os.path.join(PROJECT_DIR, script_name)
    proc = subprocess.run(
        [sys.executable, script_path, "--nonexistent-cli-flag"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 2
    assert "unrecognized arguments" in proc.stderr.lower()
    assert list(tmp_path.iterdir()) == []


def test_auditor_and_verify_metadata_parse_args_helpers():
    assert auditor.parse_args([]) is not None
    assert verify_metadata.parse_args([]) is not None

    with pytest.raises(SystemExit) as exc_auditor:
        auditor.main(["--version"])
    assert exc_auditor.value.code == 0

    with pytest.raises(SystemExit) as exc_meta:
        verify_metadata.main(["--version"])
    assert exc_meta.value.code == 0
