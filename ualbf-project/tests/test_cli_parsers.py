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


def test_run_gui_threads_flag_parsing():
    rust_engine_dir = os.path.join(PROJECT_DIR, "rust-engine")
    if rust_engine_dir not in sys.path:
        sys.path.insert(0, rust_engine_dir)
    import run_gui

    default_args = run_gui.parse_args([])
    assert default_args.threads is None

    valid_args = run_gui.parse_args(["--threads", "4"])
    assert valid_args.threads == 4

    for invalid_val in ["0", "-1", "abc"]:
        with pytest.raises(SystemExit) as exc:
            run_gui.parse_args(["--threads", invalid_val])
        assert exc.value.code == 2


def test_run_gui_forwards_threads_env_only_when_set(monkeypatch, tmp_path):
    rust_engine_dir = os.path.join(PROJECT_DIR, "rust-engine")
    if rust_engine_dir not in sys.path:
        sys.path.insert(0, rust_engine_dir)
    import run_gui

    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    captured_envs: list[dict[str, str]] = []

    def fake_start(cmd, **kwargs):
        captured_envs.append(dict(kwargs["env"]))
        return None

    # When --threads is provided, UALBF_THREADS overrides the shell environment.
    monkeypatch.setenv("UALBF_THREADS", "8")
    args_with_threads = run_gui.parse_args(["--headless", "--threads", "2"])
    gui_with = run_gui.CursesGUI(None, args_with_threads)
    gui_with.script_dir = str(tmp_path)
    monkeypatch.setattr(gui_with.process_runner, "start", fake_start)
    gui_with._run_engine(release=False)
    assert captured_envs[-1]["UALBF_THREADS"] == "2"

    # When --threads is omitted, existing shell UALBF_THREADS is preserved.
    args_without_threads = run_gui.parse_args(["--headless"])
    gui_without = run_gui.CursesGUI(None, args_without_threads)
    gui_without.script_dir = str(tmp_path)
    monkeypatch.setattr(gui_without.process_runner, "start", fake_start)
    gui_without._run_engine(release=False)
    assert captured_envs[-1]["UALBF_THREADS"] == "8"

    # When neither --threads nor shell UALBF_THREADS is set, UALBF_THREADS stays unset.
    monkeypatch.delenv("UALBF_THREADS", raising=False)
    gui_default = run_gui.CursesGUI(None, args_without_threads)
    gui_default.script_dir = str(tmp_path)
    monkeypatch.setattr(gui_default.process_runner, "start", fake_start)
    gui_default._run_engine(release=False)
    assert "UALBF_THREADS" not in captured_envs[-1]
