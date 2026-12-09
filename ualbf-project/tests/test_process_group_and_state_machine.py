"""
Unit tests for ProcessGroupRunner, POSIX process-group teardown,
RunState transitions, keybindings, and signal handling in run_gui.py.

All tests run without requiring a TTY.
"""

import os
import queue
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

import pytest
import run_gui

project_dir = Path(__file__).parent.parent
rust_engine_dir = project_dir / "rust-engine"


@pytest.fixture(autouse=True)
def _isolate_dashboard_script_dir(monkeypatch, tmp_path):
    """Isolate run_gui._SCRIPT_DIR so persisted logs/bound_history.json never leaks between tests."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))


def _pid_alive(pid: int) -> bool:
    """Return True if *pid* exists and is not a zombie."""
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    # On Linux, check /proc/<pid>/stat to exclude zombies
    stat_path = Path(f"/proc/{pid}/stat")
    if stat_path.exists():
        try:
            content = stat_path.read_text(encoding="utf-8")
            rparen = content.rfind(")")
            state = content[rparen + 2 : rparen + 3]
            if state == "Z":
                return False
        except OSError:
            return False
    return True


def _wait_pid_dead(pid: int, timeout: float = 3.0) -> bool:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if not _pid_alive(pid):
            return True
        time.sleep(0.05)
    return not _pid_alive(pid)


def _make_args(**overrides):
    defaults = dict(
        min=35,
        max=37,
        sieve_limit=250000,
        max_exponent=4,
        prefix_stop=100000000000,
        auto_raise=False,
        raise_step=2,
        skip_lean_build=False,
        debug=False,
        headless=False,
    )
    defaults.update(overrides)
    return type("Args", (), defaults)()


class FakeStdscr:
    """Minimal curses window stub for TTY-free interactive loop testing."""

    def __init__(self, key_provider):
        self._key_provider = key_provider
        self.rendered_lines: list[str] = []

    def nodelay(self, _flag):
        pass

    def timeout(self, _ms):
        pass

    def erase(self):
        self.rendered_lines.clear()

    def clear(self):
        self.rendered_lines.clear()

    def refresh(self):
        pass

    def getmaxyx(self):
        return (40, 120)

    def addstr(self, _y, _x, text, _attr=0):
        self.rendered_lines.append(text)

    def getch(self):
        key = self._key_provider()
        if key == -1:
            time.sleep(0.02)
        return key


def _patch_curses_for_fake_stdscr(monkeypatch):
    monkeypatch.setattr(run_gui.curses, "curs_set", lambda _v: None)
    monkeypatch.setattr(run_gui.curses, "start_color", lambda: None)
    monkeypatch.setattr(run_gui.curses, "use_default_colors", lambda: None)
    monkeypatch.setattr(run_gui.curses, "init_pair", lambda _i, _fg, _bg: None)
    monkeypatch.setattr(run_gui.curses, "color_pair", lambda _i: 0)


# ==============================================================================
# 1. ProcessGroupRunner Unit Tests
# ==============================================================================


def test_process_group_runner_terminates_parent_and_grandchild(tmp_path):
    """ProcessGroupRunner terminates an entire POSIX process tree on SIGTERM."""
    pid_file = tmp_path / "grandchild.pid"
    script = (
        "import os, subprocess, sys, time\n"
        "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
        f"open({str(pid_file)!r}, 'w').write(str(child.pid))\n"
        "time.sleep(60)\n"
    )

    runner = run_gui.ProcessGroupRunner()
    proc = runner.start(
        [sys.executable, "-c", script],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    assert proc is not None
    assert runner.active_process is proc

    # Wait until grandchild PID file is written
    deadline = time.monotonic() + 5.0
    while not pid_file.exists() and time.monotonic() < deadline:
        time.sleep(0.05)
    assert pid_file.exists(), "Grandchild process did not start in time"
    grandchild_pid = int(pid_file.read_text(encoding="utf-8").strip())

    assert _pid_alive(proc.pid)
    assert _pid_alive(grandchild_pid)

    t0 = time.monotonic()
    runner.terminate_active(grace_seconds=3.0)
    elapsed = time.monotonic() - t0

    assert elapsed < 2.5
    assert runner.active_process is None
    assert _wait_pid_dead(proc.pid)
    assert _wait_pid_dead(grandchild_pid)


def test_process_group_runner_escalates_to_sigkill_when_sigterm_ignored(tmp_path):
    """ProcessGroupRunner escalates to SIGKILL after grace_seconds if SIGTERM is ignored."""
    ready_file = tmp_path / "ready.pid"
    script = (
        "import signal, subprocess, sys, time\n"
        "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
        "child = subprocess.Popen([\n"
        "    sys.executable, '-c',\n"
        "    'import signal, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); time.sleep(60)'\n"
        "])\n"
        f"open({str(ready_file)!r}, 'w').write(str(child.pid))\n"
        "time.sleep(60)\n"
    )

    runner = run_gui.ProcessGroupRunner()
    proc = runner.start(
        [sys.executable, "-c", script],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    assert proc is not None

    deadline = time.monotonic() + 5.0
    while not ready_file.exists() and time.monotonic() < deadline:
        time.sleep(0.05)
    assert ready_file.exists()
    grandchild_pid = int(ready_file.read_text(encoding="utf-8").strip())

    t0 = time.monotonic()
    runner.terminate_active(grace_seconds=0.3)
    elapsed = time.monotonic() - t0

    assert elapsed >= 0.25
    assert elapsed < 2.5
    assert runner.active_process is None
    assert _wait_pid_dead(proc.pid)
    assert _wait_pid_dead(grandchild_pid)


def test_process_group_runner_handles_already_exited_process():
    """terminate_active does not crash if the child already exited."""
    runner = run_gui.ProcessGroupRunner()
    proc = runner.start([sys.executable, "-c", "pass"])
    assert proc is not None
    proc.wait(timeout=5.0)

    # Should cleanly handle ProcessLookupError without raising
    runner.terminate_active(grace_seconds=0.5)
    assert runner.active_process is None


def test_process_group_runner_respects_stop_event_before_start():
    """start() returns None without spawning if stop_event is already set."""
    stop_event = threading.Event()
    stop_event.set()
    runner = run_gui.ProcessGroupRunner(stop_event=stop_event)

    proc = runner.start([sys.executable, "-c", "import time; time.sleep(60)"])
    assert proc is None
    assert runner.active_process is None


def test_default_shutdown_grace_is_three_seconds():
    assert run_gui.SHUTDOWN_GRACE_SEC == 3.0


# ==============================================================================
# 2. LeanProofStatus.run_lake_build Stop-Event Responsiveness
# ==============================================================================


def test_run_lake_build_stops_promptly_on_stop_event(tmp_path, monkeypatch):
    """run_lake_build polls via select and terminates promptly when stop_event is set."""
    stop_event = threading.Event()
    runner = run_gui.ProcessGroupRunner(stop_event=stop_event)
    q: queue.Queue = queue.Queue()

    started_event = threading.Event()
    orig_start = runner.start

    def fake_start(_cmd, **kwargs):
        proc = orig_start(
            [
                sys.executable,
                "-u",
                "-c",
                "import time; print('Building UALBF...'); time.sleep(60)",
            ],
            **kwargs,
        )
        started_event.set()
        return proc

    monkeypatch.setattr(runner, "start", fake_start)

    lps = run_gui.LeanProofStatus(str(tmp_path), runner=runner, stop_event=stop_event)

    def trigger_stop():
        assert started_event.wait(timeout=5.0)
        time.sleep(0.15)
        stop_event.set()

    stopper = threading.Thread(target=trigger_stop)
    stopper.start()

    t0 = time.monotonic()
    lps.run_lake_build(str(tmp_path), q)
    elapsed = time.monotonic() - t0
    stopper.join(timeout=5.0)

    assert elapsed < 2.5
    assert lps.build_ok is False
    assert runner.active_process is None


def test_run_lake_build_fetches_mathlib_cache_when_build_dir_missing(
    tmp_path, monkeypatch
):
    """run_lake_build runs lake exe cache get before lake build when .lake/build is absent."""
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)
    runner = run_gui.ProcessGroupRunner()
    q: queue.Queue = queue.Queue()
    commands: list[list[str]] = []
    orig_start = runner.start

    def fake_start(cmd, **kwargs):
        commands.append(list(cmd))
        return orig_start(
            [sys.executable, "-u", "-c", f"print({cmd!r})"],
            **kwargs,
        )

    monkeypatch.setattr(runner, "start", fake_start)

    lps = run_gui.LeanProofStatus(str(tmp_path), runner=runner)
    lps.run_lake_build(str(tmp_path), q)

    assert commands == [
        ["lake", "exe", "cache", "get"],
        ["lake", "build", "UALBF", "UALBF:static"],
    ]
    assert lps.build_ok is True
    assert lps.build_warnings == []
    assert runner.active_process is None

    events = []
    while not q.empty():
        events.append(q.get_nowait())
    assert events[0] == {"type": "lean_build", "sub": "START"}
    assert events[-1] == {"type": "lean_build", "sub": "OK"}


def test_run_lake_build_skips_cache_when_build_dir_exists(tmp_path, monkeypatch):
    """run_lake_build skips lake exe cache get when .lake/build already exists."""
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)
    (tmp_path / ".lake" / "build").mkdir(parents=True)

    runner = run_gui.ProcessGroupRunner()
    q: queue.Queue = queue.Queue()
    commands: list[list[str]] = []
    orig_start = runner.start

    def fake_start(cmd, **kwargs):
        commands.append(list(cmd))
        return orig_start([sys.executable, "-c", "pass"], **kwargs)

    monkeypatch.setattr(runner, "start", fake_start)

    lps = run_gui.LeanProofStatus(str(tmp_path), runner=runner)
    lps.run_lake_build(str(tmp_path), q)

    assert commands == [["lake", "build", "UALBF", "UALBF:static"]]
    assert lps.build_ok is True
    assert runner.active_process is None


def test_run_lake_build_skips_cache_on_github_actions(tmp_path, monkeypatch):
    """run_lake_build skips lake exe cache get when GITHUB_ACTIONS=true."""
    monkeypatch.setenv("GITHUB_ACTIONS", "true")

    runner = run_gui.ProcessGroupRunner()
    q: queue.Queue = queue.Queue()
    commands: list[list[str]] = []
    orig_start = runner.start

    def fake_start(cmd, **kwargs):
        commands.append(list(cmd))
        return orig_start([sys.executable, "-c", "pass"], **kwargs)

    monkeypatch.setattr(runner, "start", fake_start)

    lps = run_gui.LeanProofStatus(str(tmp_path), runner=runner)
    lps.run_lake_build(str(tmp_path), q)

    assert commands == [["lake", "build", "UALBF", "UALBF:static"]]
    assert lps.build_ok is True
    assert runner.active_process is None


def test_run_lake_build_continues_when_cache_fetch_fails(tmp_path, monkeypatch):
    """run_lake_build logs a warning and continues to lake build if cache get exits non-zero."""
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)

    runner = run_gui.ProcessGroupRunner()
    q: queue.Queue = queue.Queue()
    commands: list[list[str]] = []
    orig_start = runner.start

    def fake_start(cmd, **kwargs):
        commands.append(list(cmd))
        if cmd == ["lake", "exe", "cache", "get"]:
            return orig_start(
                [
                    sys.executable,
                    "-u",
                    "-c",
                    "import sys; print('offline'); sys.exit(1)",
                ],
                **kwargs,
            )
        return orig_start(
            [sys.executable, "-u", "-c", "print('built ok')"],
            **kwargs,
        )

    monkeypatch.setattr(runner, "start", fake_start)

    lps = run_gui.LeanProofStatus(str(tmp_path), runner=runner)
    lps.run_lake_build(str(tmp_path), q)

    assert commands == [
        ["lake", "exe", "cache", "get"],
        ["lake", "build", "UALBF", "UALBF:static"],
    ]
    assert lps.build_ok is True
    assert len(lps.build_warnings) == 1
    assert "exited with code 1" in lps.build_warnings[0]

    events = []
    while not q.empty():
        events.append(q.get_nowait())
    assert any(
        ev.get("type") == "lean_log" and "exited with code 1" in ev.get("text", "")
        for ev in events
    )
    assert events[-1] == {"type": "lean_build", "sub": "OK"}


def test_run_lake_build_stops_promptly_during_cache_fetch(tmp_path, monkeypatch):
    """run_lake_build terminates lake exe cache get promptly when stop_event is set."""
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)
    stop_event = threading.Event()
    runner = run_gui.ProcessGroupRunner(stop_event=stop_event)
    q: queue.Queue = queue.Queue()
    commands: list[list[str]] = []
    started_event = threading.Event()
    orig_start = runner.start

    def fake_start(cmd, **kwargs):
        commands.append(list(cmd))
        proc = orig_start(
            [
                sys.executable,
                "-u",
                "-c",
                "import time; print('Fetching cache...'); time.sleep(60)",
            ],
            **kwargs,
        )
        started_event.set()
        return proc

    monkeypatch.setattr(runner, "start", fake_start)

    lps = run_gui.LeanProofStatus(str(tmp_path), runner=runner, stop_event=stop_event)

    def trigger_stop():
        assert started_event.wait(timeout=5.0)
        time.sleep(0.15)
        stop_event.set()

    stopper = threading.Thread(target=trigger_stop)
    stopper.start()

    t0 = time.monotonic()
    lps.run_lake_build(str(tmp_path), q)
    elapsed = time.monotonic() - t0
    stopper.join(timeout=5.0)

    assert commands == [["lake", "exe", "cache", "get"]]
    assert elapsed < 2.5
    assert lps.build_ok is False
    assert runner.active_process is None


# ==============================================================================
# 3. RunState Footers and Key Handling Unit Tests
# ==============================================================================


def test_footer_text_for_all_run_states(monkeypatch, tmp_path):
    """Every RunState produces a distinct, accurate footer string."""
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    gui = run_gui.CursesGUI(stdscr=None, args=_make_args(headless=True))

    gui.run_state = run_gui.RunState.COMPLETED
    completed_footer = gui.get_footer_text()
    assert "Search complete" in completed_footer
    assert "'r'" in completed_footer
    assert "'q'" in completed_footer

    gui.run_state = run_gui.RunState.FAILED_LEAN
    lean_fail_footer = gui.get_footer_text()
    assert "Lean build failed" in lean_fail_footer
    assert "r=Retry same bounds" in lean_fail_footer
    assert "s=Skip & raise bounds" in lean_fail_footer
    assert "q=Quit" in lean_fail_footer

    gui.run_state = run_gui.RunState.FAILED_ENGINE
    eng_fail_footer = gui.get_footer_text()
    assert "Engine failed" in eng_fail_footer
    assert "r=Retry same bounds" in eng_fail_footer
    assert "s=Skip & raise bounds" in eng_fail_footer
    assert "q=Quit" in eng_fail_footer

    gui.run_state = run_gui.RunState.SHUTTING_DOWN
    assert "Shutting down" in gui.get_footer_text()

    gui.run_state = run_gui.RunState.RUNNING_LEAN
    assert "q=Quit" in gui.get_footer_text()

    gui.run_state = run_gui.RunState.RUNNING_ENGINE
    assert "q=Quit" in gui.get_footer_text()


def test_handle_key_dispatches_state_specific_actions(monkeypatch, tmp_path):
    """handle_key enforces state-specific semantics for r, s, and q."""
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    gui = run_gui.CursesGUI(stdscr=None, args=_make_args(headless=True))

    # Running states ignore r and s
    for active_state in (
        run_gui.RunState.RUNNING_LEAN,
        run_gui.RunState.RUNNING_ENGINE,
    ):
        gui.run_state = active_state
        gui.handle_key(ord("r"))
        gui.handle_key(ord("s"))
        assert gui.action_queue.empty()

    # FAILED_LEAN: r -> RETRY, s -> RAISE_AND_RERUN
    gui.run_state = run_gui.RunState.FAILED_LEAN
    gui.handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RETRY
    gui.handle_key(ord("s"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN

    # FAILED_ENGINE: r -> RETRY, s -> RAISE_AND_RERUN
    gui.run_state = run_gui.RunState.FAILED_ENGINE
    gui.handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RETRY
    gui.handle_key(ord("s"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN

    # COMPLETED: r -> RAISE_AND_RERUN, s -> ignored
    gui.run_state = run_gui.RunState.COMPLETED
    gui.handle_key(ord("s"))
    assert gui.action_queue.empty()
    gui.handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN

    # q triggers SHUTTING_DOWN and QUIT
    gui.handle_key(ord("q"))
    assert gui.run_state == run_gui.RunState.SHUTTING_DOWN
    assert gui.stop_event.is_set()
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.QUIT


# ==============================================================================
# 4. End-to-End Interactive State Machine Tests (No TTY)
# ==============================================================================


def test_lean_failure_retry_same_bounds_then_complete_and_raise(monkeypatch, tmp_path):
    """
    Simulate:
      1. Run 1 (35..37): lake build fails -> FAILED_LEAN -> press 'r'
      2. Run 2 (35..37): lake build succeeds, engine succeeds -> COMPLETED -> press 'r'
      3. Run 3 (37..39): lake build succeeds, engine succeeds -> COMPLETED -> press 'q'
    """
    monkeypatch.chdir(tmp_path)
    _patch_curses_for_fake_stdscr(monkeypatch)

    seen_lean_bounds: list[tuple[int, int]] = []
    seen_engine_bounds: list[tuple[int, int]] = []
    lean_attempt = [0]
    gui_holder: list[run_gui.CursesGUI] = []
    stage = [0]

    def mock_run_lake_build(self, _lean_project_dir, q):
        lean_attempt[0] += 1
        gui = gui_holder[0]
        seen_lean_bounds.append((gui.bound_min, gui.bound_max))
        if lean_attempt[0] == 1:
            self.build_ok = False
            q.put({"type": "lean_build", "sub": "FAIL", "reason": "1"})
        else:
            self.build_ok = True
            q.put({"type": "lean_build", "sub": "OK"})

    def mock_scan(self):
        self.sorry_count = 0
        self.axiom_count = 0
        self.theorems = {}

    def mock_run_engine(self, _release):
        seen_engine_bounds.append((self.bound_min, self.bound_max))
        self.queue.put({"type": "success_exit"})
        return True

    def key_provider():
        if not gui_holder:
            return -1
        gui = gui_holder[0]
        if stage[0] == 0 and gui.run_state == run_gui.RunState.FAILED_LEAN:
            # Verify floor unchanged and footer is Lean failure
            assert gui.verified_floor == run_gui.VERIFIED_BASELINE
            assert "Lean build failed" in gui.get_footer_text()
            stage[0] = 1
            return ord("r")
        if (
            stage[0] == 1
            and gui.run_state == run_gui.RunState.COMPLETED
            and len(seen_engine_bounds) == 1
        ):
            assert gui.verified_floor == "10^37 (this session)"
            stage[0] = 2
            return ord("r")
        if (
            stage[0] == 2
            and gui.run_state == run_gui.RunState.COMPLETED
            and len(seen_engine_bounds) == 2
        ):
            assert gui.verified_floor == "10^39 (this session)"
            stage[0] = 3
            return ord("q")
        return -1

    monkeypatch.setattr(run_gui.LeanProofStatus, "run_lake_build", mock_run_lake_build)
    monkeypatch.setattr(run_gui.LeanProofStatus, "scan", mock_scan)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", mock_run_engine)

    orig_init = run_gui.CursesGUI.__init__

    def capture_init(self, stdscr, args):
        gui_holder.append(self)
        orig_init(self, stdscr, args)

    monkeypatch.setattr(run_gui.CursesGUI, "__init__", capture_init)

    stdscr = FakeStdscr(key_provider)
    gui = run_gui.CursesGUI(
        stdscr=stdscr, args=_make_args(min=35, max=37, raise_step=2)
    )

    assert gui._pipeline_thread.daemon is False
    assert not gui._pipeline_thread.is_alive()
    assert seen_lean_bounds == [(35, 37), (35, 37), (37, 39)]
    assert seen_engine_bounds == [(35, 37), (37, 39)]
    assert [(b[0], b[1], b[2]) for b in gui.bound_history] == [
        (35, 37, "✗ Failed"),
        (35, 37, "✓ Complete"),
        (37, 39, "✓ Complete"),
    ]


def test_engine_failure_retry_and_explicit_skip(monkeypatch, tmp_path):
    """
    Simulate:
      1. Run 1 (35..37): engine fails -> FAILED_ENGINE -> press 'r' (retry same bounds)
      2. Run 2 (35..37): engine fails -> FAILED_ENGINE -> press 's' (skip & raise bounds)
      3. Run 3 (37..39): engine succeeds -> COMPLETED -> press 'q'
    """
    monkeypatch.chdir(tmp_path)
    _patch_curses_for_fake_stdscr(monkeypatch)

    seen_engine_bounds: list[tuple[int, int]] = []
    gui_holder: list[run_gui.CursesGUI] = []
    stage = [0]

    def mock_scan(self):
        self.sorry_count = 0
        self.axiom_count = 0
        self.theorems = {}

    def mock_run_engine(self, _release):
        seen_engine_bounds.append((self.bound_min, self.bound_max))
        if len(seen_engine_bounds) <= 2:
            self.queue.put({"type": "crash_exit", "code": "101"})
            return False
        self.queue.put({"type": "success_exit"})
        return True

    def key_provider():
        if not gui_holder:
            return -1
        gui = gui_holder[0]
        if (
            stage[0] == 0
            and gui.run_state == run_gui.RunState.FAILED_ENGINE
            and len(seen_engine_bounds) == 1
        ):
            assert gui.verified_floor == run_gui.VERIFIED_BASELINE
            assert "Engine failed" in gui.get_footer_text()
            stage[0] = 1
            return ord("r")
        if (
            stage[0] == 1
            and gui.run_state == run_gui.RunState.FAILED_ENGINE
            and len(seen_engine_bounds) == 2
        ):
            assert gui.verified_floor == run_gui.VERIFIED_BASELINE
            stage[0] = 2
            return ord("s")
        if (
            stage[0] == 2
            and gui.run_state == run_gui.RunState.COMPLETED
            and len(seen_engine_bounds) == 3
        ):
            assert gui.verified_floor == "10^39 (this session)"
            stage[0] = 3
            return ord("q")
        return -1

    monkeypatch.setattr(run_gui.LeanProofStatus, "scan", mock_scan)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", mock_run_engine)

    orig_init = run_gui.CursesGUI.__init__

    def capture_init(self, stdscr, args):
        gui_holder.append(self)
        orig_init(self, stdscr, args)

    monkeypatch.setattr(run_gui.CursesGUI, "__init__", capture_init)

    stdscr = FakeStdscr(key_provider)
    gui = run_gui.CursesGUI(
        stdscr=stdscr,
        args=_make_args(min=35, max=37, raise_step=2, skip_lean_build=True),
    )

    assert not gui._pipeline_thread.is_alive()
    assert seen_engine_bounds == [(35, 37), (35, 37), (37, 39)]
    assert [(b[0], b[1], b[2]) for b in gui.bound_history] == [
        (35, 37, "✗ Failed"),
        (35, 37, "✗ Failed"),
        (37, 39, "✓ Complete"),
    ]


def test_quit_during_active_engine_aborts_cleanly_and_kills_children(
    monkeypatch, tmp_path
):
    """Pressing 'q' during an active engine run terminates the process group and records Aborted."""
    monkeypatch.chdir(tmp_path)
    _patch_curses_for_fake_stdscr(monkeypatch)

    pid_file = tmp_path / "engine_child.pid"
    child_started = threading.Event()
    quit_sent = [False]

    def mock_scan(self):
        self.sorry_count = 0
        self.axiom_count = 0
        self.theorems = {}

    def mock_run_engine(self, _release):
        script = (
            "import subprocess, sys, time\n"
            "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
            f"open({str(pid_file)!r}, 'w').write(str(child.pid))\n"
            "time.sleep(60)\n"
        )
        proc = self.process_runner.start(
            [sys.executable, "-c", script],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if proc is None:
            return False
        deadline = time.monotonic() + 5.0
        while not pid_file.exists() and time.monotonic() < deadline:
            time.sleep(0.05)
        child_started.set()
        try:
            while not self.stop_event.is_set() and proc.poll() is None:
                time.sleep(0.05)
            if self.stop_event.is_set():
                self.process_runner.terminate_active()
            return False
        finally:
            self.process_runner.clear(proc)

    def key_provider():
        if child_started.is_set() and not quit_sent[0]:
            quit_sent[0] = True
            return ord("q")
        return -1

    monkeypatch.setattr(run_gui.LeanProofStatus, "scan", mock_scan)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", mock_run_engine)

    stdscr = FakeStdscr(key_provider)
    gui = run_gui.CursesGUI(
        stdscr=stdscr,
        args=_make_args(min=35, max=37, skip_lean_build=True),
    )

    grandchild_pid = int(pid_file.read_text(encoding="utf-8").strip())
    assert _wait_pid_dead(grandchild_pid)
    assert not gui._pipeline_thread.is_alive()
    assert gui.run_state == run_gui.RunState.SHUTTING_DOWN
    assert gui.verified_floor == run_gui.VERIFIED_BASELINE
    assert [(b[0], b[1], b[2]) for b in gui.bound_history] == [
        (35, 37, "⏹ Aborted"),
    ]


def test_headless_sigterm_terminates_active_process_group(tmp_path):
    """Sending SIGTERM to headless CursesGUI cleanly tears down active child process trees."""
    pid_file = tmp_path / "headless_grandchild.pid"
    ready_file = tmp_path / "headless_ready"
    driver = f"""
import sys, time, subprocess
from pathlib import Path
import run_gui

def mock_scan(self):
    self.sorry_count = 0
    self.axiom_count = 0
    self.theorems = {{}}

def mock_run_engine(self, _release):
    child_script = (
        "import subprocess, sys, time\\n"
        "c = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\\n"
        "open({str(pid_file)!r}, 'w').write(str(c.pid))\\n"
        "time.sleep(60)\\n"
    )
    proc = self.process_runner.start(
        [sys.executable, "-c", child_script],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if proc is None:
        return False
    while not Path({str(pid_file)!r}).exists():
        time.sleep(0.05)
    Path({str(ready_file)!r}).write_text("ready")
    try:
        while not self.stop_event.is_set() and proc.poll() is None:
            time.sleep(0.05)
        if self.stop_event.is_set():
            self.process_runner.terminate_active()
        return False
    finally:
        self.process_runner.clear(proc)

run_gui.LeanProofStatus.scan = mock_scan
run_gui.CursesGUI._run_engine = mock_run_engine
sys.argv = ["run_gui.py", "--headless", "--skip-lean-build"]
args = run_gui.parse_args()
run_gui.CursesGUI(None, args)
"""
    env = os.environ.copy()
    pp_entries = [str(project_dir), str(rust_engine_dir)]
    if env.get("PYTHONPATH"):
        pp_entries.append(env["PYTHONPATH"])
    env["PYTHONPATH"] = os.pathsep.join(pp_entries)
    proc = subprocess.Popen(
        [sys.executable, "-c", driver],
        cwd=str(tmp_path),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        deadline = time.monotonic() + 8.0
        while not ready_file.exists() and time.monotonic() < deadline:
            time.sleep(0.05)
        assert ready_file.exists(), (
            "Headless dashboard did not reach active engine state"
        )
        grandchild_pid = int(pid_file.read_text(encoding="utf-8").strip())
        assert _pid_alive(grandchild_pid)

        t0 = time.monotonic()
        proc.send_signal(signal.SIGTERM)
        ret = proc.wait(timeout=5.0)
        elapsed = time.monotonic() - t0

        assert ret == 0
        assert elapsed < 3.5
        assert _wait_pid_dead(grandchild_pid)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait(timeout=2.0)


def test_dashboard_forwards_checkpoint_settings_and_flushes_on_quit(
    tmp_path, monkeypatch
):
    """run_gui.py parses and forwards checkpoint env vars and waits for graceful flush on SIGTERM."""
    ckpt_path = tmp_path / "dash_checkpoint.json"
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "run_gui.py",
            "--headless",
            "--skip-lean-build",
            "--checkpoint-path",
            str(ckpt_path),
            "--checkpoint-interval-sec",
            "7",
            "--no-resume",
        ],
    )
    parsed = run_gui.parse_args()
    assert parsed.checkpoint_path == str(ckpt_path)
    assert parsed.checkpoint_interval_sec == 7
    assert parsed.no_resume is True

    # Verify ProcessGroupRunner gives a SIGTERM-trapping engine time to flush checkpoint.json
    ready_file = tmp_path / "engine_ready"
    script = (
        "import json, os, signal, sys, time\n"
        "from pathlib import Path\n"
        "ckpt = Path(os.environ['UALBF_CHECKPOINT_PATH'])\n"
        "def _handle_term(_signum, _frame):\n"
        "    tmp = Path(str(ckpt) + '.tmp')\n"
        "    tmp.write_text(json.dumps({'flushed': True, 'interval': os.environ['UALBF_CHECKPOINT_INTERVAL_SEC'], 'no_resume': os.environ['UALBF_NO_RESUME']}), encoding='utf-8')\n"
        "    os.replace(tmp, ckpt)\n"
        "    sys.exit(130)\n"
        "signal.signal(signal.SIGTERM, _handle_term)\n"
        f"Path({str(ready_file)!r}).write_text('ready', encoding='utf-8')\n"
        "while True:\n"
        "    time.sleep(0.05)\n"
    )

    env = os.environ.copy()
    env["UALBF_CHECKPOINT_PATH"] = str(ckpt_path)
    env["UALBF_CHECKPOINT_INTERVAL_SEC"] = str(parsed.checkpoint_interval_sec)
    env["UALBF_NO_RESUME"] = "1" if parsed.no_resume else "0"

    runner = run_gui.ProcessGroupRunner()
    proc = runner.start(
        [sys.executable, "-c", script],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        env=env,
    )
    assert proc is not None

    deadline = time.monotonic() + 5.0
    while not ready_file.exists() and time.monotonic() < deadline:
        time.sleep(0.05)
    assert ready_file.exists(), "Simulated engine did not reach ready state"

    runner.terminate_active(grace_seconds=run_gui.SHUTDOWN_GRACE_SEC)

    assert ckpt_path.exists(), (
        "Engine must flush checkpoint.json before exit on SIGTERM"
    )
    import json

    saved = json.loads(ckpt_path.read_text(encoding="utf-8"))
    assert saved["flushed"] is True
    assert saved["interval"] == "7"
    assert saved["no_resume"] == "1"


# ==============================================================================
# 5. Tri-State ActionOutcome & Manifest Ceiling Controls
# ==============================================================================


def test_apply_action_tri_state_outcomes_and_queued_logs(monkeypatch, tmp_path):
    """apply_action returns RERUN/STAY_IDLE/EXIT and routes worker logs through self.queue."""
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    gui = run_gui.CursesGUI(
        stdscr=None,
        args=_make_args(
            min=run_gui.VERIFIED_BASELINE_EXP,
            max=run_gui._MAX_EXP,
            headless=True,
        ),
    )
    assert gui.can_raise_bounds is False
    gui.log_lines.clear()

    # RAISE_AND_RERUN at ceiling returns STAY_IDLE without stopping or mutating log_lines directly
    outcome = gui.apply_action(run_gui.PipelineAction.RAISE_AND_RERUN)
    assert outcome == run_gui.ActionOutcome.STAY_IDLE
    assert not gui.stop_event.is_set()
    assert list(gui.log_lines) == []

    gui._process_queue()
    assert any(
        f"10^{run_gui._MAX_EXP}" in text and "Cannot raise bounds" in text
        for _, text, _ in gui.log_lines
    )

    # RETRY returns RERUN and enqueues log via queue
    gui.log_lines.clear()
    outcome = gui.apply_action(run_gui.PipelineAction.RETRY)
    assert outcome == run_gui.ActionOutcome.RERUN
    assert list(gui.log_lines) == []
    gui._process_queue()
    assert any("Retrying bounds" in text for _, text, _ in gui.log_lines)

    # Below ceiling, RAISE_AND_RERUN raises bounds and returns RERUN
    gui.bound_min = 35
    gui.bound_max = 37
    assert gui.can_raise_bounds is True
    gui.log_lines.clear()
    outcome = gui.apply_action(run_gui.PipelineAction.RAISE_AND_RERUN)
    assert outcome == run_gui.ActionOutcome.RERUN
    assert (gui.bound_min, gui.bound_max) == (37, 39)
    assert list(gui.log_lines) == []
    gui._process_queue()
    assert any("Raising bounds" in text for _, text, _ in gui.log_lines)

    # QUIT returns EXIT and triggers shutdown
    outcome = gui.apply_action(run_gui.PipelineAction.QUIT)
    assert outcome == run_gui.ActionOutcome.EXIT
    assert gui.stop_event.is_set()


def test_ceiling_footer_and_blocked_raise_keys(monkeypatch, tmp_path):
    """At bound_max == _MAX_EXP, footers omit raise prompts and raise keys log a ceiling notice."""
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    gui = run_gui.CursesGUI(
        stdscr=None,
        args=_make_args(
            min=run_gui.VERIFIED_BASELINE_EXP,
            max=run_gui._MAX_EXP,
            headless=True,
        ),
    )
    assert gui.can_raise_bounds is False

    # COMPLETED at ceiling
    gui.run_state = run_gui.RunState.COMPLETED
    completed_footer = gui.get_footer_text()
    assert f"10^{run_gui._MAX_EXP}" in completed_footer
    assert "q=Quit" in completed_footer
    assert "raise bounds" not in completed_footer.lower()
    assert "'r'" not in completed_footer

    gui.log_lines.clear()
    gui.handle_key(ord("r"))
    assert gui.action_queue.empty()
    assert any("Cannot raise bounds" in text for _, text, _ in gui.log_lines)

    # FAILED_LEAN at ceiling
    gui.run_state = run_gui.RunState.FAILED_LEAN
    lean_footer = gui.get_footer_text()
    assert "Lean build failed" in lean_footer
    assert "r=Retry same bounds" in lean_footer
    assert "q=Quit" in lean_footer
    assert "s=Skip & raise bounds" not in lean_footer

    gui.log_lines.clear()
    gui.handle_key(ord("s"))
    gui.handle_key(ord("n"))
    assert gui.action_queue.empty()
    assert len(gui.log_lines) == 2
    assert all("Cannot raise bounds" in text for _, text, _ in gui.log_lines)

    gui.handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RETRY

    # FAILED_ENGINE at ceiling
    gui.run_state = run_gui.RunState.FAILED_ENGINE
    eng_footer = gui.get_footer_text()
    assert "Engine failed" in eng_footer
    assert "r=Retry same bounds" in eng_footer
    assert "q=Quit" in eng_footer
    assert "s=Skip & raise bounds" not in eng_footer

    gui.log_lines.clear()
    gui.handle_key(ord("s"))
    gui.handle_key(ord("N"))
    assert gui.action_queue.empty()
    assert len(gui.log_lines) == 2
    gui.handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RETRY


def test_interactive_ceiling_blocked_raise_then_retry_keeps_worker_alive(
    monkeypatch, tmp_path
):
    """
    Live interactive test at bound_max == _MAX_EXP:
      1. Engine fails -> press 's' (blocked) and inject RAISE_AND_RERUN (worker STAY_IDLE)
         -> worker stays alive -> press 'r' -> retries same bounds
      2. Retry succeeds -> COMPLETED at ceiling -> press 'r' (blocked) -> press 'q' -> clean exit
    """
    monkeypatch.chdir(tmp_path)
    _patch_curses_for_fake_stdscr(monkeypatch)

    seen_engine_bounds: list[tuple[int, int]] = []
    gui_holder: list[run_gui.CursesGUI] = []
    stage = [0]

    def mock_scan(self):
        self.sorry_count = 0
        self.axiom_count = 0
        self.theorems = {}

    def mock_run_engine(self, _release):
        seen_engine_bounds.append((self.bound_min, self.bound_max))
        if len(seen_engine_bounds) == 1:
            self.queue.put({"type": "crash_exit", "code": "101"})
            return False
        self.queue.put({"type": "success_exit"})
        return True

    def key_provider():
        if not gui_holder:
            return -1
        gui = gui_holder[0]
        if (
            stage[0] == 0
            and gui.run_state == run_gui.RunState.FAILED_ENGINE
            and len(seen_engine_bounds) == 1
        ):
            assert "s=Skip & raise bounds" not in gui.get_footer_text()
            assert "r=Retry same bounds" in gui.get_footer_text()
            stage[0] = 1
            return ord("s")
        if stage[0] == 1:
            # Also exercise worker-side RAISE_AND_RERUN -> STAY_IDLE directly
            gui.action_queue.put(run_gui.PipelineAction.RAISE_AND_RERUN)
            stage[0] = 2
            return -1
        if stage[0] == 2 and gui.action_queue.empty():
            assert gui._pipeline_thread.is_alive()
            stage[0] = 3
            return ord("r")
        if (
            stage[0] == 3
            and gui.run_state == run_gui.RunState.COMPLETED
            and len(seen_engine_bounds) == 2
        ):
            assert f"10^{run_gui._MAX_EXP}" in gui.get_footer_text()
            assert gui._pipeline_thread.is_alive()
            stage[0] = 4
            return ord("r")
        if stage[0] == 4:
            assert gui._pipeline_thread.is_alive()
            stage[0] = 5
            return ord("q")
        return -1

    monkeypatch.setattr(run_gui.LeanProofStatus, "scan", mock_scan)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", mock_run_engine)

    orig_init = run_gui.CursesGUI.__init__

    def capture_init(self, stdscr, args):
        gui_holder.append(self)
        orig_init(self, stdscr, args)

    monkeypatch.setattr(run_gui.CursesGUI, "__init__", capture_init)

    stdscr = FakeStdscr(key_provider)
    gui = run_gui.CursesGUI(
        stdscr=stdscr,
        args=_make_args(
            min=run_gui.VERIFIED_BASELINE_EXP,
            max=run_gui._MAX_EXP,
            skip_lean_build=True,
        ),
    )

    assert not gui._pipeline_thread.is_alive()
    assert seen_engine_bounds == [
        (run_gui.VERIFIED_BASELINE_EXP, run_gui._MAX_EXP),
        (run_gui.VERIFIED_BASELINE_EXP, run_gui._MAX_EXP),
    ]
    assert [(b[0], b[1], b[2]) for b in gui.bound_history] == [
        (run_gui.VERIFIED_BASELINE_EXP, run_gui._MAX_EXP, "✗ Failed"),
        (run_gui.VERIFIED_BASELINE_EXP, run_gui._MAX_EXP, "✓ Complete"),
    ]
    assert any("Cannot raise bounds" in text for _, text, _ in gui.log_lines)
    assert any("Retrying bounds" in text for _, text, _ in gui.log_lines)


def test_interactive_ceiling_lean_failure_blocked_skip_then_retry(
    monkeypatch, tmp_path
):
    """At bound_max == _MAX_EXP, pressing 's' after FAILED_LEAN followed by 'r' retries same bounds."""
    monkeypatch.chdir(tmp_path)
    _patch_curses_for_fake_stdscr(monkeypatch)

    seen_lean_bounds: list[tuple[int, int]] = []
    seen_engine_bounds: list[tuple[int, int]] = []
    gui_holder: list[run_gui.CursesGUI] = []
    stage = [0]

    def mock_run_lake_build(self, _lean_project_dir, q):
        gui = gui_holder[0]
        seen_lean_bounds.append((gui.bound_min, gui.bound_max))
        if len(seen_lean_bounds) == 1:
            self.build_ok = False
            q.put({"type": "lean_build", "sub": "FAIL", "reason": "1"})
        else:
            self.build_ok = True
            q.put({"type": "lean_build", "sub": "OK"})

    def mock_scan(self):
        self.sorry_count = 0
        self.axiom_count = 0
        self.theorems = {}

    def mock_run_engine(self, _release):
        seen_engine_bounds.append((self.bound_min, self.bound_max))
        self.queue.put({"type": "success_exit"})
        return True

    def key_provider():
        if not gui_holder:
            return -1
        gui = gui_holder[0]
        if stage[0] == 0 and gui.run_state == run_gui.RunState.FAILED_LEAN:
            assert "s=Skip & raise bounds" not in gui.get_footer_text()
            stage[0] = 1
            return ord("s")
        if stage[0] == 1 and gui.run_state == run_gui.RunState.FAILED_LEAN:
            assert gui._pipeline_thread.is_alive()
            stage[0] = 2
            return ord("r")
        if (
            stage[0] == 2
            and gui.run_state == run_gui.RunState.COMPLETED
            and len(seen_engine_bounds) == 1
        ):
            stage[0] = 3
            return ord("q")
        return -1

    monkeypatch.setattr(run_gui.LeanProofStatus, "run_lake_build", mock_run_lake_build)
    monkeypatch.setattr(run_gui.LeanProofStatus, "scan", mock_scan)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", mock_run_engine)

    orig_init = run_gui.CursesGUI.__init__

    def capture_init(self, stdscr, args):
        gui_holder.append(self)
        orig_init(self, stdscr, args)

    monkeypatch.setattr(run_gui.CursesGUI, "__init__", capture_init)

    stdscr = FakeStdscr(key_provider)
    gui = run_gui.CursesGUI(
        stdscr=stdscr,
        args=_make_args(
            min=run_gui.VERIFIED_BASELINE_EXP,
            max=run_gui._MAX_EXP,
            skip_lean_build=False,
        ),
    )

    assert not gui._pipeline_thread.is_alive()
    assert seen_lean_bounds == [
        (run_gui.VERIFIED_BASELINE_EXP, run_gui._MAX_EXP),
        (run_gui.VERIFIED_BASELINE_EXP, run_gui._MAX_EXP),
    ]
    assert seen_engine_bounds == [
        (run_gui.VERIFIED_BASELINE_EXP, run_gui._MAX_EXP),
    ]


def test_failed_lean_skip_bypasses_lake_build_once_then_resets_for_retry(
    monkeypatch, tmp_path
):
    """
    Simulate:
      1. Lake build fails -> FAILED_LEAN -> press 's' -> raises bounds and launches engine
         WITHOUT calling run_lake_build on that rerun.
      2. Engine fails -> FAILED_ENGINE -> press 'r' -> retries same bounds and DOES call
         run_lake_build again (one-shot skip flag was reset).
      3. Build + engine succeed -> COMPLETED -> press 'q' -> clean exit.
    """
    monkeypatch.chdir(tmp_path)
    _patch_curses_for_fake_stdscr(monkeypatch)

    seen_lean_bounds: list[tuple[int, int]] = []
    seen_engine_bounds: list[tuple[int, int]] = []
    gui_holder: list[run_gui.CursesGUI] = []
    stage = [0]

    def mock_run_lake_build(self, _lean_project_dir, q):
        seen_lean_bounds.append((gui_holder[0].bound_min, gui_holder[0].bound_max))
        if len(seen_lean_bounds) == 1:
            self.build_ok = False
            q.put({"type": "lean_build", "sub": "FAIL", "reason": "exit code 1"})
        else:
            self.build_ok = True
            q.put({"type": "lean_build", "sub": "OK"})

    def mock_scan(self):
        self.sorry_count = 0
        self.axiom_count = 0
        self.theorems = {}

    def mock_run_engine(self, _release):
        seen_engine_bounds.append((self.bound_min, self.bound_max))
        if len(seen_engine_bounds) == 1:
            self.queue.put({"type": "crash_exit", "code": "101"})
            return False
        self.queue.put({"type": "success_exit"})
        return True

    def key_provider():
        if not gui_holder:
            return -1
        gui = gui_holder[0]
        if stage[0] == 0 and gui.run_state == run_gui.RunState.FAILED_LEAN:
            stage[0] = 1
            return ord("s")
        if (
            stage[0] == 1
            and gui.run_state == run_gui.RunState.FAILED_ENGINE
            and len(seen_engine_bounds) == 1
        ):
            stage[0] = 2
            return ord("r")
        if (
            stage[0] == 2
            and gui.run_state == run_gui.RunState.COMPLETED
            and len(seen_engine_bounds) == 2
        ):
            stage[0] = 3
            return ord("q")
        return -1

    monkeypatch.setattr(run_gui.LeanProofStatus, "run_lake_build", mock_run_lake_build)
    monkeypatch.setattr(run_gui.LeanProofStatus, "scan", mock_scan)
    monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", mock_run_engine)

    orig_init = run_gui.CursesGUI.__init__

    def capture_init(self, stdscr, args):
        gui_holder.append(self)
        orig_init(self, stdscr, args)

    monkeypatch.setattr(run_gui.CursesGUI, "__init__", capture_init)

    stdscr = FakeStdscr(key_provider)
    gui = run_gui.CursesGUI(
        stdscr=stdscr,
        args=_make_args(min=37, max=39, raise_step=2, skip_lean_build=False),
    )

    assert not gui._pipeline_thread.is_alive()
    # Run 1: lake build failed on (37, 39)
    # Run 2 (after 's'): skipped lake build, ran engine on (39, 41)
    # Run 3 (after 'r'): ran lake build again on (39, 41), then engine on (39, 41)
    assert seen_lean_bounds == [(37, 39), (39, 41)]
    assert seen_engine_bounds == [(39, 41), (39, 41)]
    assert gui.skip_next_lean_build is False
