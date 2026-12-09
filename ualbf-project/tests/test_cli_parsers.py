"""Tests for standard argparse CLI behavior across Python UALBF tools."""

import json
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


@pytest.mark.parametrize(
    "script_name",
    ["auditor.py", "verify_metadata.py", "verify_cert.py", "reference_search.py"],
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
    assert auditor.parse_args([]).json is False
    assert auditor.parse_args(["--json"]).json is True
    assert verify_metadata.parse_args([]) is not None

    with pytest.raises(SystemExit) as exc_auditor:
        auditor.main(["--version"])
    assert exc_auditor.value.code == 0

    with pytest.raises(SystemExit) as exc_meta:
        verify_metadata.main(["--version"])
    assert exc_meta.value.code == 0


@pytest.mark.parametrize(
    "script_name,expected_tool",
    [
        ("auditor.py", "auditor"),
        ("verify_cert.py", "verify_cert"),
    ],
)
def test_python_cli_json_with_unknown_flag_exits_two_no_side_effects(
    tmp_path, script_name, expected_tool
):
    script_path = os.path.join(PROJECT_DIR, script_name)
    proc = subprocess.run(
        [sys.executable, script_path, "--json", "--nonexistent-cli-flag"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 2
    assert proc.stderr == ""
    payload = json.loads(proc.stdout)
    assert payload["status"] == "error"
    assert payload["tool"] == expected_tool
    assert payload["exit_code"] == 2
    assert payload["error_code"] == "config_error"
    assert "unrecognized arguments" in payload["message"].lower()
    assert payload["hint"]
    assert isinstance(payload["diagnostics"], list) and payload["diagnostics"]
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize(
    "script_name,expected_desc_fragment",
    [
        ("auditor.py", "proof_manifest.json"),
        ("verify_cert.py", "Certificate"),
        ("reference_search.py", "reference search"),
    ],
)
@pytest.mark.parametrize("flag", ["--help", "-h"])
def test_python_cli_json_with_help_preserves_stdout_and_exits_zero(
    tmp_path, script_name, expected_desc_fragment, flag
):
    script_path = os.path.join(PROJECT_DIR, script_name)
    proc = subprocess.run(
        [sys.executable, script_path, "--json", flag],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"{script_name} --json {flag} failed: {proc.stderr}"
    assert "usage:" in proc.stdout.lower()
    assert expected_desc_fragment.lower() in proc.stdout.lower()
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize(
    "script_name",
    ["auditor.py", "verify_cert.py", "reference_search.py"],
)
def test_python_cli_json_with_version_preserves_stdout_and_exits_zero(
    tmp_path, script_name
):
    script_path = os.path.join(PROJECT_DIR, script_name)
    proc = subprocess.run(
        [sys.executable, script_path, "--json", "--version"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"{script_name} --json --version failed: {proc.stderr}"
    assert script_name in proc.stdout
    assert "0.1.0" in proc.stdout
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize(
    "script_name",
    ["auditor.py", "verify_cert.py"],
)
def test_python_cli_json_after_double_dash_uses_text_mode_error(tmp_path, script_name):
    script_path = os.path.join(PROJECT_DIR, script_name)
    proc = subprocess.run(
        [sys.executable, script_path, "--", "--json", "--nonexistent-cli-flag"],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 2
    assert proc.stdout == ""
    assert "unrecognized arguments" in proc.stderr.lower()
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


def test_run_gui_threads_flag_parsing():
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


def test_run_gui_signing_flags_and_cargo_features(monkeypatch, tmp_path):
    import run_gui

    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    captured_cmds: list[list[str]] = []

    def fake_start(cmd, **kwargs):
        captured_cmds.append(list(cmd))
        return None

    # Default signing invocation with --allow-ephemeral-signing-key
    args_ephemeral = run_gui.parse_args(["--headless", "--allow-ephemeral-signing-key"])
    assert args_ephemeral.allow_ephemeral_signing_key is True
    assert args_ephemeral.signing_key_path is None
    gui_ephemeral = run_gui.CursesGUI(None, args_ephemeral)
    gui_ephemeral.script_dir = str(tmp_path)
    monkeypatch.setattr(gui_ephemeral.process_runner, "start", fake_start)
    gui_ephemeral._run_engine(release=True)
    assert captured_cmds[-1] == [
        "cargo",
        "run",
        "--release",
        "--features",
        "signing",
        "--",
        "--allow-ephemeral-signing-key",
    ]

    # Persistent key path forwarding
    key_file = tmp_path / "signing_key.hex"
    args_key = run_gui.parse_args(["--headless", "--signing-key-path", str(key_file)])
    assert args_key.signing_key_path == str(key_file)
    gui_key = run_gui.CursesGUI(None, args_key)
    gui_key.script_dir = str(tmp_path)
    monkeypatch.setattr(gui_key.process_runner, "start", fake_start)
    gui_key._run_engine(release=False)
    assert captured_cmds[-1] == [
        "cargo",
        "run",
        "--features",
        "signing",
        "--",
        "--signing-key-path",
        str(key_file),
    ]


def test_run_gui_preflight_bounds_and_signing_validation(monkeypatch, tmp_path, capsys):
    import run_gui

    # Rejects max exceeding manifest ceiling
    bad_max = run_gui.parse_args(["--max", str(run_gui._MAX_EXP + 2)])
    max_errors = run_gui.validate_bounds_against_manifest(bad_max)
    assert any("bounds_manifest.json" in e for e in max_errors)

    # Rejects min below manifest floor
    bad_min = run_gui.parse_args(["--min", str(run_gui.MANIFEST_TARGET_MIN_EXP - 2)])
    min_errors = run_gui.validate_bounds_against_manifest(bad_min)
    assert any("bounds_manifest.json" in e for e in min_errors)

    # Enforces non-zero sieve_limit ceiling from bounds_manifest.json
    monkeypatch.setattr(run_gui, "_SIEVE_LIMIT", 250000)
    bad_sieve = run_gui.parse_args(["--sieve-limit", "500000"])
    sieve_errors = run_gui.validate_bounds_against_manifest(bad_sieve)
    assert any("bounds_manifest.json" in e and "250000" in e for e in sieve_errors)
    monkeypatch.undo()

    # Default bounds without signing key or ephemeral opt-in fail preflight
    default_args = run_gui.parse_args([])
    signing_errors = run_gui.validate_preflight(default_args, env={})
    assert any("--allow-ephemeral-signing-key" in e for e in signing_errors)

    # Ephemeral opt-in passes preflight
    ok_ephemeral = run_gui.parse_args(["--allow-ephemeral-signing-key"])
    assert run_gui.validate_preflight(ok_ephemeral, env={}) == []

    # Valid persistent key file passes preflight; missing file fails
    key_file = tmp_path / "key.hex"
    key_file.write_text("00" * 32, encoding="utf-8")
    ok_key = run_gui.parse_args(["--signing-key-path", str(key_file)])
    assert run_gui.validate_preflight(ok_key, env={}) == []

    missing_key = run_gui.parse_args(
        ["--signing-key-path", str(tmp_path / "missing.hex")]
    )
    missing_errors = run_gui.validate_preflight(missing_key, env={})
    assert any(
        "--signing-key-path" in e and "does not exist" in e for e in missing_errors
    )

    # Missing file configured via UALBF_SIGNING_KEY_PATH fails preflight naming the env var
    env_missing_path = str(tmp_path / "missing_env_key.hex")
    env_missing_errors = run_gui.validate_preflight(
        default_args, env={"UALBF_SIGNING_KEY_PATH": env_missing_path}
    )
    assert any(
        "UALBF_SIGNING_KEY_PATH" in e and "does not exist" in e
        for e in env_missing_errors
    )

    # Valid file configured via UALBF_SIGNING_KEY_PATH passes preflight
    assert (
        run_gui.validate_preflight(
            default_args, env={"UALBF_SIGNING_KEY_PATH": str(key_file)}
        )
        == []
    )

    # main() exits with code 2 before CursesGUI / lake build when UALBF_SIGNING_KEY_PATH is missing
    called_gui_env = []
    monkeypatch.setattr(
        run_gui, "CursesGUI", lambda *a, **kw: called_gui_env.append(True)
    )
    monkeypatch.setenv("UALBF_SIGNING_KEY_PATH", env_missing_path)
    monkeypatch.setattr(sys, "argv", ["run_gui.py", "--headless"])
    with pytest.raises(SystemExit) as env_exc:
        run_gui.main()
    assert env_exc.value.code == 2
    assert called_gui_env == []
    assert "UALBF_SIGNING_KEY_PATH" in capsys.readouterr().err
    monkeypatch.delenv("UALBF_SIGNING_KEY_PATH", raising=False)

    # main() exits before CursesGUI / lake build when preflight fails
    called_gui = []
    monkeypatch.setattr(run_gui, "CursesGUI", lambda *a, **kw: called_gui.append(True))
    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--max", str(run_gui._MAX_EXP + 5)]
    )
    with pytest.raises(SystemExit) as exc:
        run_gui.main()
    assert exc.value.code == 2
    assert called_gui == []
    assert "bounds_manifest.json" in capsys.readouterr().err


def test_run_gui_version_flag_matches_cargo_toml(tmp_path):
    """run_gui.py --version prints engine version metadata from Cargo.toml and exits 0."""
    script_path = os.path.join(PROJECT_DIR, "rust-engine", "run_gui.py")
    cargo_toml_path = os.path.join(PROJECT_DIR, "rust-engine", "Cargo.toml")
    with open(cargo_toml_path, encoding="utf-8") as f:
        cargo_text = f.read()
    assert 'name = "ualbf_engine"' in cargo_text
    assert 'version = "0.1.0"' in cargo_text

    env = os.environ.copy()
    existing_pp = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = (
        f"{PROJECT_DIR}{os.pathsep}{existing_pp}" if existing_pp else PROJECT_DIR
    )
    proc = subprocess.run(
        [sys.executable, script_path, "--version"],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"run_gui.py --version failed: {proc.stderr}"
    assert "0.1.0" in proc.stdout
    assert "ualbf_engine" in proc.stdout
    assert list(tmp_path.iterdir()) == []


def test_run_gui_auto_raise_stops_at_manifest_ceiling(monkeypatch, tmp_path):
    import run_gui

    monkeypatch.chdir(tmp_path)
    executed_bounds: list[tuple[int, int]] = []

    def fake_run_engine(self, release):
        executed_bounds.append((self.bound_min, self.bound_max))
        return True

    def fake_draw_loop(self):
        while self.running:
            self._process_queue()

    monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", fake_run_engine)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", fake_draw_loop)
    monkeypatch.setattr(run_gui.LeanProofStatus, "scan", lambda self: None)

    # Starting at 39..41 with raise_step=4 clamps the second run to 41..43 then stops
    args = run_gui.parse_args(
        [
            "--headless",
            "--skip-lean-build",
            "--min",
            str(run_gui._MAX_EXP - 4),
            "--max",
            str(run_gui._MAX_EXP - 2),
            "--auto-raise",
            "--raise-step",
            "4",
        ]
    )
    gui = run_gui.CursesGUI(stdscr=None, args=args)

    assert executed_bounds == [
        (run_gui._MAX_EXP - 4, run_gui._MAX_EXP - 2),
        (run_gui._MAX_EXP - 2, run_gui._MAX_EXP),
    ]
    assert gui.bound_max == run_gui._MAX_EXP
    logged_texts = [text for _, text, _ in gui.log_lines]
    assert any(
        f"manifest ceiling 10^{run_gui._MAX_EXP}" in text for text in logged_texts
    )
