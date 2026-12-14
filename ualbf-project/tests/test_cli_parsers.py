"""Tests for standard argparse CLI behavior across Python UALBF tools."""

import json
import os
import subprocess
import sys

import pytest

PROJECT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


@pytest.mark.parametrize(
    "script_name,expected_desc_fragment",
    [
        ("reference_search.py", "reference search"),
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


@pytest.mark.parametrize("script_name", ["reference_search.py"])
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


@pytest.mark.parametrize("flag", ["--help", "-h"])
def test_python_cli_json_with_help_preserves_stdout_and_exits_zero(tmp_path, flag):
    script_path = os.path.join(PROJECT_DIR, "reference_search.py")
    proc = subprocess.run(
        [sys.executable, script_path, "--json", flag],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, (
        f"reference_search.py --json {flag} failed: {proc.stderr}"
    )
    assert "usage:" in proc.stdout.lower()
    assert "reference search" in proc.stdout.lower()
    assert list(tmp_path.iterdir()) == []


def test_python_cli_json_with_version_preserves_stdout_and_exits_zero(tmp_path):
    script_path = os.path.join(PROJECT_DIR, "reference_search.py")
    proc = subprocess.run(
        [sys.executable, script_path, "--json", "--version"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, (
        f"reference_search.py --json --version failed: {proc.stderr}"
    )
    assert "reference_search.py" in proc.stdout
    assert "0.1.0" in proc.stdout
    assert list(tmp_path.iterdir()) == []


def test_reference_search_cli_epilog_and_json_parse_error(tmp_path):
    script_path = os.path.join(PROJECT_DIR, "reference_search.py")

    proc_help = subprocess.run(
        [sys.executable, script_path, "--help"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_help.returncode == 0
    assert "exit codes" in proc_help.stdout.lower()

    proc_unknown_text = subprocess.run(
        [sys.executable, script_path, "--bound", "100", "--nonexistent-cli-flag"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_unknown_text.returncode == 2
    assert "unrecognized arguments" in proc_unknown_text.stderr.lower()
    assert list(tmp_path.iterdir()) == []

    proc_unknown_json = subprocess.run(
        [
            sys.executable,
            script_path,
            "--json",
            "--bound",
            "100",
            "--nonexistent-cli-flag",
        ],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_unknown_json.returncode == 2
    assert proc_unknown_json.stderr == ""
    payload = json.loads(proc_unknown_json.stdout)
    assert payload["status"] == "error"
    assert payload["tool"] == "reference_search"
    assert payload["exit_code"] == 2
    assert payload["error_code"] == "config_error"
    assert "unrecognized arguments" in payload["message"].lower()
    assert payload["hint"]
    assert list(tmp_path.iterdir()) == []
