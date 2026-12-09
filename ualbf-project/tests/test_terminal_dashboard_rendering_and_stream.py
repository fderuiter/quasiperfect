"""
UI overlay rendering, scrollback, hardened exit codes, and DATA| streaming tests for terminal dashboard (run_gui.py).
"""

import builtins
import collections
import json
import os
import select
import sys
from pathlib import Path

import pytest
import run_gui

rust_engine_dir = Path(__file__).parent.parent / "rust-engine"


@pytest.fixture(autouse=True)
def _isolate_dashboard_script_dir(monkeypatch, tmp_path):
    """Isolate run_gui._SCRIPT_DIR so persisted logs/bound_history.json never leaks between tests."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))


# ==============================================================================
# 5. Lean Overlay Rendering, Clamping & Scrolling Unit Tests
# ==============================================================================


class _FakeWindow:
    """Minimal curses window stub recording all addstr calls."""

    def __init__(self, height: int, width: int):
        self.height = height
        self.width = width
        self.writes: list[tuple[int, int, str, int]] = []
        self.cleared = False
        self.refreshed = False

    def getmaxyx(self):
        return (self.height, self.width)

    def erase(self):
        self.writes.clear()

    def clear(self):
        self.cleared = True

    def refresh(self):
        self.refreshed = True

    def addstr(self, y: int, x: int, text: str, attr: int = 0):
        self.writes.append((y, x, text, attr))


def _make_gui_with_window(monkeypatch, height: int, width: int):
    """Instantiate CursesGUI in headless mode and attach a fake curses window + color attrs."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.setattr(sys, "argv", ["run_gui.py", "--headless"])
    args = run_gui.parse_args()

    gui = run_gui.CursesGUI(stdscr=None, args=args)
    win = _FakeWindow(height, width)
    gui.stdscr = win
    gui.C_GREEN = 1
    gui.C_YELLOW = 2
    gui.C_CYAN = 3
    gui.C_MAGENTA = 4
    gui.C_HEADER = 5
    gui.C_RED = 6
    gui.C_WHITE = 7
    gui.C_LABEL = 8
    gui.C_BOLD = 9
    gui.C_BLUE = 10
    return gui, win


def test_lean_overlay_status_mapping_and_empty_manifest(monkeypatch):
    """Verify proven, conjectural, verified, sorry, axiomatic, axiom, missing, and empty manifest rendering."""
    import curses

    sample_theorems = [
        ("thm_proven", "Engine/Proven.lean"),
        ("thm_conjectural", "Engine/Conjectural.lean"),
        ("thm_verified", "Engine/Verified.lean"),
        ("thm_sorry", "Engine/Sorry.lean"),
        ("thm_axiomatic", "Engine/Axiomatic.lean"),
        ("thm_axiom", "Engine/Axiom.lean"),
        ("thm_missing", "Engine/Missing.lean"),
    ]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", sample_theorems)

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.show_lean_overlay = True
    gui.lean_status.build_ok = True
    gui.lean_status.theorems = {
        "thm_proven": "proven",
        "thm_conjectural": "conjectural",
        "thm_verified": "verified",
        "thm_sorry": "sorry",
        "thm_axiomatic": "axiomatic",
        "thm_axiom": "axiom",
        "thm_missing": "missing",
    }

    gui._render()

    status_writes = {(text, attr) for (_, x, text, attr) in win.writes if x == 39}
    assert ("✓ proven", gui.C_GREEN) in status_writes
    assert ("✓ verified", gui.C_GREEN) in status_writes
    assert ("◇ conjectural", gui.C_CYAN) in status_writes
    assert ("⚠ sorry", gui.C_YELLOW | curses.A_BOLD) in status_writes
    assert ("✓ axiom", gui.C_BLUE) in status_writes
    assert ("△ axiom", gui.C_CYAN) in status_writes
    assert ("✗ missing", gui.C_RED) in status_writes
    assert all("unknown" not in text for (text, _) in status_writes)

    # Empty manifest should render fallback labels without errors
    gui.lean_status.theorems = {}
    gui._render()
    fallback_writes = [text for (_, x, text, _) in win.writes if x == 39]
    assert len(fallback_writes) == len(sample_theorems)
    assert all(text == "— unknown" for text in fallback_writes)


def test_lean_overlay_height_clamping_70x24_and_100x40(monkeypatch):
    """Verify overlay height clamping at 70x24 (compact) and 100x40 (standard)."""
    many_theorems = [(f"theorem_{i:02d}", f"Mod/T{i:02d}.lean") for i in range(40)]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", many_theorems)

    # Compact terminal: 70x24 -> compact 1-line header leaves 22 rows for overlay
    # (24 - 1 - 1 = 22 rows -> 15 theorems), main dashboard is skipped, footer at row 23.
    gui_compact, win_compact = _make_gui_with_window(monkeypatch, height=24, width=70)
    gui_compact.show_lean_overlay = True
    gui_compact.lean_status.theorems = {name: "proven" for name, _ in many_theorems}
    gui_compact._render()

    texts_compact = [text for (_, _, text, _) in win_compact.writes]
    assert any("[1-15/40]" in t for t in texts_compact)
    assert not any("Engine Dashboard" in t for t in texts_compact)
    assert any("Scroll" in t for (y, _, t, _) in win_compact.writes if y == 23)
    assert all(0 <= y < 24 for (y, _, _, _) in win_compact.writes)

    # Standard terminal: 100x40 -> overlay reserves 15 rows for main dashboard
    # (40 - 6 - 1 - 15 = 18 rows -> 11 theorems), main dashboard renders at row 24..38.
    gui_std, win_std = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui_std.show_lean_overlay = True
    gui_std.lean_status.theorems = {name: "proven" for name, _ in many_theorems}
    gui_std._render()

    texts_std = [text for (_, _, text, _) in win_std.writes]
    assert any("[1-11/40]" in t for t in texts_std)
    dashboard_rows = [y for (y, _, t, _) in win_std.writes if "Engine Dashboard" in t]
    assert dashboard_rows == [24]
    assert any("Scroll" in t for (y, _, t, _) in win_std.writes if y == 39)
    assert all(0 <= y < 40 for (y, _, _, _) in win_std.writes)


def test_lean_overlay_scroll_keys_and_bounds(monkeypatch):
    """Verify scroll keybindings, bounds clamping, toggle, resize, and empty theorem list."""
    import curses

    many_theorems = [(f"theorem_{i:02d}", f"Mod/T{i:02d}.lean") for i in range(30)]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", many_theorems)

    # At height=40, visible_rows = 11, max_offset = 30 - 11 = 19
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)

    # Scroll keys are ignored while overlay is closed
    gui._handle_key(curses.KEY_DOWN)
    gui._handle_key(ord("j"))
    assert gui.lean_scroll_offset == 0

    # Open overlay with 'l'
    gui._handle_key(ord("l"))
    assert gui.show_lean_overlay is True
    assert gui.lean_scroll_offset == 0

    # Down / j / Up / k
    gui._handle_key(curses.KEY_DOWN)
    assert gui.lean_scroll_offset == 1
    gui._handle_key(ord("j"))
    assert gui.lean_scroll_offset == 2
    gui._handle_key(curses.KEY_UP)
    assert gui.lean_scroll_offset == 1
    gui._handle_key(ord("k"))
    assert gui.lean_scroll_offset == 0

    # Clamp at 0 when scrolling above top
    gui._handle_key(curses.KEY_UP)
    gui._handle_key(curses.KEY_PPAGE)
    assert gui.lean_scroll_offset == 0

    # Page down and clamp at max_offset (19)
    gui._handle_key(curses.KEY_NPAGE)
    assert gui.lean_scroll_offset == 11
    gui._handle_key(curses.KEY_NPAGE)
    assert gui.lean_scroll_offset == 19

    # Render at bottom shows [20-30/30]
    gui._render()
    assert any("[20-30/30]" in t for (_, _, t, _) in win.writes)

    # Page up returns by 11
    gui._handle_key(curses.KEY_PPAGE)
    assert gui.lean_scroll_offset == 8

    # Resize to taller terminal (height=50 -> visible_rows=21 -> max_offset=9)
    # Set offset past new max and trigger KEY_RESIZE to verify re-clamping
    gui.lean_scroll_offset = 19
    win.height = 50
    gui._handle_key(curses.KEY_RESIZE)
    assert win.cleared is True
    assert gui.lean_scroll_offset == 9

    # Toggle off and on re-clamps if offset was out of range
    gui.lean_scroll_offset = 999
    gui._handle_key(ord("l"))
    assert gui.show_lean_overlay is False
    assert gui.lean_scroll_offset == 9

    # Empty theorem list renders cleanly with [0/0]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", [])
    gui.show_lean_overlay = True
    gui._render()
    assert gui.lean_scroll_offset == 0
    assert any("[0/0]" in t for (_, _, t, _) in win.writes)


# ==============================================================================
# 6. Event Stream Scrollback, Failure Retry & Pause/Resume Unit Tests
# ==============================================================================


def test_event_stream_log_scroll_keys_auto_follow_and_eviction(monkeypatch):
    """Verify Event Stream scroll keys, auto_follow toggling, title range, resize, and eviction."""
    import curses

    # At height=40, width=100 (no throughput_hist or bound_history):
    # y_bar=22, log_y=23, log_h=16, visible_rows=14.
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    assert gui.auto_follow is True
    assert gui.log_scroll_offset == 0
    assert gui._log_panel_visible_rows() == 14

    for i in range(30):
        gui._log(f"event-{i:02d}", "info")

    # Initial render auto-follows to the tail (lines 17..30) with plain title
    gui._render()
    assert gui.auto_follow is True
    assert gui.log_scroll_offset == 16
    texts = [t for (_, _, t, _) in win.writes]
    assert any(" Event Stream " in t for t in texts)
    assert any("event-29" in t for t in texts)
    assert not any("event-00" in t for t in texts)

    # Scroll up with KEY_UP and k -> disables auto_follow and shows line range
    gui._handle_key(curses.KEY_UP)
    assert gui.auto_follow is False
    assert gui.log_scroll_offset == 15
    gui._handle_key(ord("k"))
    assert gui.log_scroll_offset == 14

    gui._render()
    texts = [t for (_, _, t, _) in win.writes]
    assert any("Event Stream [15-28/30]" in t for t in texts)
    assert any("event-14" in t for t in texts)
    assert not any("event-29" in t for t in texts)

    # Page up reaches top and clamps at 0
    gui._handle_key(curses.KEY_PPAGE)
    assert gui.log_scroll_offset == 0
    gui._handle_key(curses.KEY_UP)
    assert gui.log_scroll_offset == 0

    # Down / j / PgDn move forward; reaching bottom re-enables auto_follow
    gui._handle_key(curses.KEY_DOWN)
    assert gui.log_scroll_offset == 1
    assert gui.auto_follow is False
    gui._handle_key(ord("j"))
    assert gui.log_scroll_offset == 2
    gui._handle_key(curses.KEY_NPAGE)
    assert gui.log_scroll_offset == 16
    assert gui.auto_follow is True

    # Scroll up then jump to bottom with KEY_END
    gui._handle_key(curses.KEY_PPAGE)
    assert gui.auto_follow is False
    gui._handle_key(curses.KEY_END)
    assert gui.auto_follow is True
    assert gui.log_scroll_offset == 16

    # Resize to taller window clamps scroll offset while scrolled back
    gui._handle_key(curses.KEY_UP)
    assert gui.auto_follow is False
    assert gui.log_scroll_offset == 15
    win.height = 50  # visible_rows becomes 24 -> max_offset = 6
    gui._handle_key(curses.KEY_RESIZE)
    assert win.cleared is True
    assert gui.log_scroll_offset == 6

    # Eviction at MAX_LOG_LINES decrements log_scroll_offset when auto_follow is False
    gui.log_lines = [
        ("00:00:00", f"line-{i}", "info") for i in range(run_gui.MAX_LOG_LINES)
    ]
    gui.auto_follow = False
    gui.log_scroll_offset = 10
    gui._log("overflow-line", "info")
    assert len(gui.log_lines) == run_gui.MAX_LOG_LINES
    assert gui.log_scroll_offset == 9


def test_failure_retry_vs_raise_bounds_and_footer_prompt(monkeypatch):
    """Verify r retries same bounds after failure, s/n raise bounds below ceiling, and failure footer renders."""
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.bound_min = 35
    gui.bound_max = 37
    assert gui.can_raise_bounds is True
    assert gui.last_run_success is None

    # Simulate failed engine run
    gui.last_run_success = False
    gui.run_state = run_gui.RunState.FAILED_ENGINE
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any(
        "Engine failed" in t
        and "r=Retry same bounds" in t
        and "s=Skip & raise bounds" in t
        for t in footer_writes
    )

    # 'r' enqueues RETRY (same bounds)
    gui._handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RETRY

    # 'n' and 's' enqueue RAISE_AND_RERUN
    gui._handle_key(ord("n"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN
    gui._handle_key(ord("s"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN

    # On COMPLETED, 'r' raises bounds and 'n' is ignored
    gui.last_run_success = True
    gui.run_state = run_gui.RunState.COMPLETED
    gui._handle_key(ord("n"))
    assert gui.action_queue.empty()
    gui._handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN


def test_ceiling_footer_rendering_and_queued_worker_logs(monkeypatch):
    """At default ceiling bounds, footers omit raise prompts and worker logs render via queue."""
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    assert gui.bound_max == run_gui._MAX_EXP
    assert gui.can_raise_bounds is False

    # FAILED_ENGINE footer omits skip & raise bounds
    gui.run_state = run_gui.RunState.FAILED_ENGINE
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any(
        "Engine failed" in t
        and "r=Retry same bounds" in t
        and "q=Quit" in t
        and "s=Skip & raise bounds" not in t
        for t in footer_writes
    )

    # FAILED_LEAN footer omits skip & raise bounds
    gui.run_state = run_gui.RunState.FAILED_LEAN
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any(
        "Lean build failed" in t
        and "r=Retry same bounds" in t
        and "q=Quit" in t
        and "s=Skip & raise bounds" not in t
        for t in footer_writes
    )

    # COMPLETED footer reports ceiling reached and omits raise prompt
    gui.run_state = run_gui.RunState.COMPLETED
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any(
        f"10^{run_gui._MAX_EXP}" in t
        and "q=Quit" in t
        and "raise bounds" not in t.lower()
        for t in footer_writes
    )

    # Worker logs from apply_action flow through queue -> _process_queue -> _render
    gui.log_lines.clear()
    assert (
        gui.apply_action(run_gui.PipelineAction.RAISE_AND_RERUN)
        == run_gui.ActionOutcome.STAY_IDLE
    )
    assert gui.apply_action(run_gui.PipelineAction.RETRY) == run_gui.ActionOutcome.RERUN
    assert list(gui.log_lines) == []

    gui._process_queue()
    gui._render()
    rendered_texts = [t for (_, _, t, _) in win.writes]
    assert any("Cannot raise bounds" in t for t in rendered_texts)
    assert any("Retrying bounds" in t for t in rendered_texts)


def test_pause_resume_signaling_badges_and_quit_while_paused(monkeypatch):
    """Verify p toggles SIGSTOP/SIGCONT, renders [PAUSED] badges, handles missing SIGSTOP/exited proc, and resumes before terminate on quit."""
    import signal
    import subprocess
    import time

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.run_state = run_gui.RunState.RUNNING_ENGINE

    # Spawn a real sleeping child process in its own process group
    proc = gui.process_runner.start(
        [sys.executable, "-c", "import time; time.sleep(60)"],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    assert proc is not None

    sent_signals: list[tuple[int, int]] = []
    orig_killpg = run_gui.os.killpg

    def spy_killpg(pgid, sig):
        sent_signals.append((pgid, sig))
        return orig_killpg(pgid, sig)

    monkeypatch.setattr("dashboard.lifecycle.os.killpg", spy_killpg)

    try:
        # Press 'p' to pause -> sends SIGSTOP and renders [PAUSED] in title & footer
        gui._handle_key(ord("p"))
        assert gui.paused is True
        assert gui.process_runner.paused is True
        assert any(sig == signal.SIGSTOP for _, sig in sent_signals)

        gui._render()
        texts = [t for (_, _, t, _) in win.writes]
        assert any("Engine Dashboard" in t and "[PAUSED]" in t for t in texts)
        footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
        assert any("[PAUSED]" in t and "p=Resume" in t for t in footer_writes)

        # Press 'P' to resume -> sends SIGCONT and clears [PAUSED]
        gui._handle_key(ord("P"))
        assert gui.paused is False
        assert gui.process_runner.paused is False
        assert any(sig == signal.SIGCONT for _, sig in sent_signals)

        gui._render()
        texts = [t for (_, _, t, _) in win.writes]
        assert not any("[PAUSED]" in t for t in texts)

        # Pause again, then quit -> must send SIGCONT before SIGTERM so shutdown does not hang
        sent_signals.clear()
        gui._handle_key(ord("p"))
        assert gui.paused is True

        t0 = time.monotonic()
        gui._handle_key(ord("q"))
        gui.shutdown(grace_seconds=2.0)
        elapsed = time.monotonic() - t0

        assert elapsed < 2.0
        assert gui.paused is False
        assert gui.process_runner.active_process is None
        sigs_after_pause = [sig for _, sig in sent_signals]
        assert signal.SIGCONT in sigs_after_pause
        assert signal.SIGTERM in sigs_after_pause
        assert sigs_after_pause.index(signal.SIGCONT) < sigs_after_pause.index(
            signal.SIGTERM
        )
    finally:
        if proc.poll() is None:
            try:
                orig_killpg(proc.pid, signal.SIGCONT)
                orig_killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait(timeout=2.0)


def test_pause_resume_handles_missing_sigstop_and_process_lookup_error(monkeypatch):
    """Verify pause/resume degrades gracefully when SIGSTOP is unavailable or process already exited."""
    import signal

    gui, _ = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.run_state = run_gui.RunState.RUNNING_ENGINE

    # No active process -> toggle_pause is a no-op
    assert gui.toggle_pause() is False
    assert gui.paused is False

    # Missing SIGSTOP attribute -> no-op
    monkeypatch.delattr(signal, "SIGSTOP", raising=False)
    assert gui.toggle_pause() is False
    assert gui.process_runner.pause_active() is False


# ==============================================================================
# 7. Hardened Exit Codes, Anchored Paths, and Manifest Error Surfacing Tests
# ==============================================================================


def test_headless_main_exit_codes_for_success_lean_and_engine_failures(
    monkeypatch, tmp_path
):
    """Verify main() in --headless mode propagates 0, 1 (Lean), 2, 3, and crash exit codes."""

    def run_headless_scenario(
        lean_ok: bool, engine_code: int | None, raise_in_pipeline: bool = False
    ):
        monkeypatch.setattr(
            sys,
            "argv",
            [
                "run_gui.py",
                "--headless",
                "--allow-ephemeral-signing-key",
            ],
        )

        def fake_lake_build(self, _lean_project_dir, q):
            if raise_in_pipeline:
                raise RuntimeError("boom in pipeline")
            self.build_ok = lean_ok
            q.put(
                {"type": "lean_build", "sub": "OK"}
                if lean_ok
                else {"type": "lean_build", "sub": "FAIL", "reason": "1"}
            )

        def fake_scan(self):
            self.sorry_count = 0
            self.axiom_count = 0
            self.theorems = {"qpn_is_odd_square": "verified"}
            self.scan_ok = True
            self.scan_error = None

        def fake_run_engine(self, _release):
            self.last_engine_exit_code = engine_code
            return engine_code == 0

        monkeypatch.setattr(run_gui.LeanProofStatus, "run_lake_build", fake_lake_build)
        monkeypatch.setattr(run_gui.LeanProofStatus, "scan", fake_scan)
        monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", fake_run_engine)
        monkeypatch.setattr(
            run_gui.CursesGUI,
            "_export_telemetry",
            lambda self: None,
        )

        try:
            run_gui.main()
            return 0
        except SystemExit as exc:
            return exc.code

    assert run_headless_scenario(lean_ok=True, engine_code=0) == 0
    assert run_headless_scenario(lean_ok=False, engine_code=None) == 1
    assert run_headless_scenario(lean_ok=True, engine_code=2) == 2
    assert run_headless_scenario(lean_ok=True, engine_code=3) == 3
    assert run_headless_scenario(lean_ok=True, engine_code=101) == 101
    assert run_headless_scenario(lean_ok=True, engine_code=-11) == 139
    assert (
        run_headless_scenario(lean_ok=True, engine_code=None, raise_in_pipeline=True)
        == 1
    )

    # Interactive mode still exits cleanly (returns None / code 0) even after a failed run
    monkeypatch.setattr(sys, "argv", ["run_gui.py", "--allow-ephemeral-signing-key"])
    monkeypatch.setattr(run_gui.curses, "wrapper", lambda fn: None)
    run_gui.main()


def test_lean_proof_status_scan_anchored_from_repo_root_and_relative_env(
    monkeypatch, tmp_path
):
    """LeanProofStatus.scan() loads ualbf-project/proof_manifest.json from repo root and honors relative UALBF_PROOF_MANIFEST."""
    repo_root = Path(__file__).parent.parent.parent
    monkeypatch.delenv("UALBF_PROOF_MANIFEST", raising=False)
    monkeypatch.chdir(repo_root)

    lps = run_gui.LeanProofStatus(str(repo_root / "ualbf-project" / "lean4-proofs"))
    lps.scan()
    assert lps.scan_ok is True
    assert lps.scan_error is None
    assert len(lps.theorems) > 0

    # Relative UALBF_PROOF_MANIFEST override remains functional
    sub = tmp_path / "custom"
    sub.mkdir()
    rel_manifest = sub / "my_manifest.json"
    rel_manifest.write_text(
        json.dumps(
            {
                "verified_logic_hash": "deadbeef",
                "theorems": [
                    {"name": "UALBF.QPN.demo_thm", "status": "proven", "checksum": "1"}
                ],
            }
        ),
        encoding="utf-8",
    )
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("UALBF_PROOF_MANIFEST", "custom/my_manifest.json")
    lps_rel = run_gui.LeanProofStatus(str(tmp_path))
    lps_rel.scan()
    assert lps_rel.scan_ok is True
    assert lps_rel.scan_error is None
    assert lps_rel.theorems == {"demo_thm": "proven"}


def test_lean_scan_failure_surfaces_in_queue_telemetry_and_ui(monkeypatch, tmp_path):
    """Invalid UALBF_PROOF_MANIFEST sets scan_ok=False, logs error, exports to telemetry.json, and renders in UI."""
    missing_manifest = tmp_path / "does_not_exist.json"
    monkeypatch.setenv("UALBF_PROOF_MANIFEST", str(missing_manifest))

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.script_dir = str(tmp_path)
    gui.lean_status.build_ok = True
    gui.lean_status.scan()

    assert gui.lean_status.scan_ok is False
    assert gui.lean_status.scan_error is not None
    assert "does_not_exist.json" in gui.lean_status.scan_error

    # Queue processing logs an error instead of a false-green check
    gui.queue.put(
        {
            "type": "lean_scan",
            "sorry": gui.lean_status.sorry_count,
            "axiom": gui.lean_status.axiom_count,
            "scan_ok": gui.lean_status.scan_ok,
            "scan_error": gui.lean_status.scan_error,
        }
    )
    gui._process_queue()
    assert any(
        level == "error" and "Lean scan failed" in text
        for _, text, level in gui.log_lines
    )
    assert not any(
        level == "success" and "Lean scan" in text for _, text, level in gui.log_lines
    )

    # Telemetry export includes scan_ok and scan_error
    gui._export_telemetry()
    telemetry_data = json.loads(
        (tmp_path / "telemetry.json").read_text(encoding="utf-8")
    )
    assert telemetry_data["lean_statuses"]["scan_ok"] is False
    assert "does_not_exist.json" in telemetry_data["lean_statuses"]["scan_error"]

    # Compact Lean status line surfaces manifest error in red
    gui.show_lean_overlay = False
    gui._render()
    compact_lines = [
        (text, attr) for (_, _, text, attr) in win.writes if "Lean [" in text
    ]
    assert any(
        "manifest error:" in text and attr == gui.C_RED for text, attr in compact_lines
    )

    # Lean overlay surfaces manifest error instead of silent unknown
    gui.show_lean_overlay = True
    gui._render()
    overlay_texts = [text for (_, _, text, _) in win.writes]
    assert any("Manifest Error" in t for t in overlay_texts)
    assert any("✗ load error" in t for t in overlay_texts)


def test_profile_json_and_telemetry_export_anchored_to_script_dir(
    monkeypatch, tmp_path
):
    """get_dashboard_telemetry_interval() and _export_telemetry() anchor to script_dir regardless of CWD."""
    fake_script_dir = tmp_path / "engine_dir"
    fake_script_dir.mkdir()
    other_cwd = tmp_path / "elsewhere"
    other_cwd.mkdir()

    (fake_script_dir / "profile.json").write_text(
        json.dumps({"dashboard_telemetry_interval_ms": 125}), encoding="utf-8"
    )
    (other_cwd / "profile.json").write_text(
        json.dumps({"dashboard_telemetry_interval_ms": 999}), encoding="utf-8"
    )

    monkeypatch.chdir(other_cwd)
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(fake_script_dir))
    assert run_gui.get_dashboard_telemetry_interval() == 125

    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    args = run_gui.parse_args(["--headless"])
    gui = run_gui.CursesGUI(stdscr=None, args=args)
    gui.script_dir = str(fake_script_dir)
    gui._export_telemetry()

    assert (fake_script_dir / "telemetry.json").exists()
    assert not (other_cwd / "telemetry.json").exists()


# ==============================================================================
# 7. DATA| Filtering, Batched Flushes, Capped Queue Draining & Deque Eviction
# ==============================================================================


def test_parse_line_for_ui_filters_data_lines():
    """_parse_line_for_ui returns None for DATA|COMP| and DATA|PREFIX| lines without queueing."""
    comp_line = "DATA|COMP|1000003|2|1.999999|3^2*5^2*1000003^2"
    prefix_line = "DATA|PREFIX|3|3^2*5^2*7^2"
    other_data_line = "DATA|OTHER|foo|bar"

    assert run_gui.CursesGUI._parse_line_for_ui(None, comp_line) is None
    assert run_gui.CursesGUI._parse_line_for_ui(None, prefix_line) is None
    assert run_gui.CursesGUI._parse_line_for_ui(None, other_data_line) is None

    # Non-DATA lines continue to parse normally
    unstructured = run_gui.CursesGUI._parse_line_for_ui(None, "plain status message")
    assert unstructured == {"type": "unstructured", "line": "plain status message"}


def test_parse_line_for_ui_ignores_prefix_json_events():
    """_parse_line_for_ui returns None for prefix JSON lines instead of unstructured log items."""
    prefix_json = '{"event":"prefix","len":4,"factors_str":"3,5,7,11"}'
    legacy_prefix_json = '{"Prefix":{"len":4,"factors_str":"3,5,7,11"}}'

    assert run_gui.CursesGUI._parse_line_for_ui(None, prefix_json) is None
    assert run_gui.CursesGUI._parse_line_for_ui(None, legacy_prefix_json) is None


def test_run_engine_batches_flushes_and_preserves_output_on_data_burst(
    monkeypatch, tmp_path
):
    """_run_engine preserves byte-for-byte outputs on a DATA|COMP| burst with batched flushes."""
    from dashboard import pipeline as dashboard_pipeline

    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    args = run_gui.parse_args(["--headless"])
    gui = run_gui.CursesGUI(stdscr=None, args=args)
    gui.script_dir = str(tmp_path)

    # Fix timestamp for deterministic CSV comparison
    monkeypatch.setattr(
        dashboard_pipeline.time_utils,
        "get_current_timestamp",
        lambda fmt="[%Y-%m-%d %H:%M:%S]": (
            "[2026-01-01 00:00:00]" if "%Y" in fmt else "[00:00:00]"
        ),
    )

    burst_count = 600
    lines = [
        f"DATA|COMP|{1000 + i}|2|1.999|3^2*{1000 + i}^2\n" for i in range(burst_count)
    ]
    lines.append("DATA|PREFIX|2|3^2*5^2\n")
    lines.append("non-data-milestone\n")

    class _CountingFile:
        def __init__(self, wrapped, counts, key):
            self._wrapped = wrapped
            self._counts = counts
            self._key = key

        def write(self, data):
            return self._wrapped.write(data)

        def flush(self):
            self._counts[self._key] += 1
            return self._wrapped.flush()

        def close(self):
            return self._wrapped.close()

        def __getattr__(self, name):
            return getattr(self._wrapped, name)

    class _FakeStdout:
        def __init__(self, data_lines):
            self._iter = iter(data_lines)

        def readline(self):
            return next(self._iter, "")

        def close(self):
            pass

    class _FakeProc:
        def __init__(self, data_lines):
            self.stdout = _FakeStdout(data_lines)
            self.returncode = 0

        def wait(self):
            return 0

    flush_counts = {
        "execution_results.txt": 0,
        "run_output.log": 0,
        "engine_data_export.csv": 0,
    }
    orig_open = builtins.open

    def _counting_open(path, *a, **kw):
        f = orig_open(path, *a, **kw)
        if isinstance(path, str):
            name = os.path.basename(path)
            if name in flush_counts:
                return _CountingFile(f, flush_counts, name)
        return f

    monkeypatch.setattr(builtins, "open", _counting_open)
    monkeypatch.setattr(select, "select", lambda r, w, x, t=None: (r, [], []))
    monkeypatch.setattr(gui.process_runner, "start", lambda *a, **kw: _FakeProc(lines))
    monkeypatch.setattr(gui.process_runner, "clear", lambda *a, **kw: None)

    assert gui._run_engine(release=True) is True

    # DATA| lines must not enter the UI queue; only non-data-milestone + success_exit
    queued = []
    while not gui.queue.empty():
        queued.append(gui.queue.get_nowait())
    assert len(queued) == 2
    assert queued[0] == {"type": "unstructured", "line": "non-data-milestone"}
    assert queued[1] == {"type": "success_exit"}

    # Flush counts must be dramatically lower than the number of lines written
    for name, count in flush_counts.items():
        assert 1 <= count <= 10, f"Unexpected flush count for {name}: {count}"

    # Verify byte-for-byte output preservation across all three files
    logs_dir = tmp_path / "logs"
    expected_raw = "".join(lines)
    assert (logs_dir / "execution_results.txt").read_text(
        encoding="utf-8"
    ) == expected_raw
    assert (logs_dir / "run_output.log").read_text(encoding="utf-8") == expected_raw

    expected_csv_lines = [
        "timestamp,event_type,attribute1,attribute2,attribute3,factors\n"
    ]
    for i in range(burst_count):
        expected_csv_lines.append(
            f'[2026-01-01 00:00:00],COMP,{1000 + i},2,1.999,"3^2*{1000 + i}^2"\n'
        )
    expected_csv_lines.append('[2026-01-01 00:00:00],PREFIX,2,,,"3^2*5^2"\n')
    assert (logs_dir / "engine_data_export.csv").read_text(encoding="utf-8") == "".join(
        expected_csv_lines
    )


def test_run_engine_flushes_on_idle_timeout_and_stop_event(monkeypatch, tmp_path):
    """_run_engine flushes dirty output files on idle select timeout and on stop_event."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    args = run_gui.parse_args(["--headless"])
    gui = run_gui.CursesGUI(stdscr=None, args=args)
    gui.script_dir = str(tmp_path)

    # Emit 2 lines, then idle timeout, then 1 more line and set stop_event
    events = [
        ("line", "DATA|COMP|7|2|1.5|3^2*7^2\n"),
        ("line", "DATA|COMP|11|2|1.6|3^2*11^2\n"),
        ("idle", None),
        ("line", "DATA|COMP|13|2|1.7|3^2*13^2\n"),
        ("stop", None),
    ]
    event_idx = {"i": 0}
    flush_events = []

    class _CountingFile:
        def __init__(self, wrapped, name):
            self._wrapped = wrapped
            self._name = name

        def write(self, data):
            return self._wrapped.write(data)

        def flush(self):
            flush_events.append((event_idx["i"], self._name))
            return self._wrapped.flush()

        def close(self):
            return self._wrapped.close()

        def __getattr__(self, name):
            return getattr(self._wrapped, name)

    class _StepStdout:
        def __init__(self):
            self.pending = None

        def readline(self):
            line = self.pending
            self.pending = None
            return line or ""

        def close(self):
            pass

    stdout_stub = _StepStdout()

    class _FakeProc:
        stdout = stdout_stub
        returncode = 0

        def wait(self):
            return 0

    def _step_select(r, w, x, t=None):
        idx = event_idx["i"]
        if idx >= len(events):
            return (r, [], [])
        kind, payload = events[idx]
        event_idx["i"] += 1
        if kind == "line":
            stdout_stub.pending = payload
            return (r, [], [])
        if kind == "idle":
            return ([], [], [])
        gui.stop_event.set()
        return ([], [], [])

    orig_open = builtins.open
    tracked = {"execution_results.txt", "run_output.log", "engine_data_export.csv"}

    def _counting_open(path, *a, **kw):
        f = orig_open(path, *a, **kw)
        if isinstance(path, str) and os.path.basename(path) in tracked:
            return _CountingFile(f, os.path.basename(path))
        return f

    monkeypatch.setattr(builtins, "open", _counting_open)
    monkeypatch.setattr(select, "select", _step_select)
    monkeypatch.setattr(gui.process_runner, "start", lambda *a, **kw: _FakeProc())
    monkeypatch.setattr(gui.process_runner, "clear", lambda *a, **kw: None)
    monkeypatch.setattr(gui.process_runner, "terminate_active", lambda *a, **kw: None)

    assert gui._run_engine(release=True) is False

    # Idle timeout at step 3 must have flushed all three dirty files
    idle_flushed = {name for (step, name) in flush_events if step == 3}
    assert idle_flushed == tracked

    # Final buffered line before stop_event must also be persisted to disk
    logs_dir = tmp_path / "logs"
    exec_text = (logs_dir / "execution_results.txt").read_text(encoding="utf-8")
    assert "DATA|COMP|13|2|1.7|3^2*13^2\n" in exec_text
    csv_text = (logs_dir / "engine_data_export.csv").read_text(encoding="utf-8")
    assert "COMP,13,2,1.7" in csv_text


def test_process_queue_max_items_and_draw_loop_adaptive_timeout(monkeypatch):
    """_process_queue caps drained items when max_items is set and _draw_loop toggles timeout(0) for backlogs."""
    from dashboard import rendering as dashboard_rendering

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.log_lines.clear()

    for i in range(10):
        gui.queue.put({"type": "log", "text": f"msg-{i}", "level": "info"})

    assert gui._process_queue(max_items=4) == 4
    assert len(gui.log_lines) == 4
    assert gui.queue.qsize() == 6

    assert gui._process_queue(max_items=4) == 4
    assert len(gui.log_lines) == 8
    assert gui.queue.qsize() == 2

    # max_items=None drains remaining items completely
    assert gui._process_queue() == 2
    assert len(gui.log_lines) == 10
    assert gui.queue.empty()

    # Verify interactive _draw_loop uses timeout(0) while backlog exists and restores normal timeout
    gui.is_headless = False
    gui.log_lines.clear()
    monkeypatch.setattr(dashboard_rendering, "MAX_QUEUE_ITEMS_PER_TICK", 5)

    for i in range(12):
        gui.queue.put({"type": "log", "text": f"burst-{i}", "level": "info"})

    timeout_calls: list[int] = []
    ticks = {"count": 0}

    def _record_timeout(ms: int) -> None:
        timeout_calls.append(ms)

    def _fake_getch() -> int:
        ticks["count"] += 1
        if ticks["count"] >= 4:
            gui.stop_event.set()
        return -1

    win.timeout = _record_timeout
    win.getch = _fake_getch
    monkeypatch.setattr(gui, "_install_signal_handlers", lambda: None)
    monkeypatch.setattr(gui, "_restore_signal_handlers", lambda: None)
    monkeypatch.setattr(gui, "shutdown", lambda grace_seconds=0: None)

    dashboard_rendering.RenderMixin._draw_loop(gui)

    assert gui.queue.empty()
    assert len(gui.log_lines) == 12
    normal_ms = int(1000 / dashboard_rendering.REFRESH_HZ)
    assert timeout_calls == [0, normal_ms]


def test_deque_log_lines_eviction_rendering_and_list_compat(monkeypatch):
    """self.log_lines uses a bounded deque, adjusts scroll offset on eviction, and renders identically for deque and list."""
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    assert isinstance(gui.log_lines, collections.deque)
    assert gui.log_lines.maxlen == run_gui.MAX_LOG_LINES

    # Fill deque to capacity
    for i in range(run_gui.MAX_LOG_LINES):
        gui._log(f"deque-line-{i:03d}", "info")
    assert len(gui.log_lines) == run_gui.MAX_LOG_LINES

    # Eviction with auto_follow=False decrements log_scroll_offset
    gui.auto_follow = False
    gui.log_scroll_offset = 10
    gui._log("deque-overflow-1", "info")
    assert len(gui.log_lines) == run_gui.MAX_LOG_LINES
    assert gui.log_scroll_offset == 9
    assert gui.log_lines[0][1] == "deque-line-001"
    assert gui.log_lines[-1][1] == "deque-overflow-1"

    # Render with deque
    gui._render()
    deque_writes = list(win.writes)
    assert any("deque-line-010" in text for (_, _, text, _) in deque_writes)

    # Assign equivalent list and verify identical rendering and list eviction fallback
    gui.log_lines = list(gui.log_lines)
    gui._render()
    list_writes = list(win.writes)
    assert list_writes == deque_writes

    gui._log("list-overflow-2", "info")
    assert len(gui.log_lines) == run_gui.MAX_LOG_LINES
    assert gui.log_scroll_offset == 8
    assert gui.log_lines[-1][1] == "list-overflow-2"


# ==============================================================================
# 8. In-Memory Log Search, Live Filter, Level Presets, Home/End & -F CLI Tests
# ==============================================================================


def test_incremental_search_highlight_cycling_enter_and_esc(monkeypatch):
    """'/' and F3 enter search mode, highlight matches, cycle with F3/Shift-F3, Enter keeps highlight, Esc clears."""
    import curses

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    for i in range(30):
        if i in (2, 12, 25):
            gui._log(f"prime hit TARGET_{i:02d} found", "phase")
        else:
            gui._log(f"routine sieve line {i:02d}", "info")

    # Press '/' to open search mode and type 'target'
    gui.handle_key(ord("/"))
    assert gui.input_mode == "search"
    for ch in "target":
        gui.handle_key(ord(ch))
    assert gui.search_query == "target"
    assert gui.search_match_index == 25
    assert gui.auto_follow is False

    # Render shows modal footer prompt, match badge in title, and reverse+bold highlight on match span
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any("Search: target_" in t for t in footer_writes)
    assert any("[match 3/3]" in t for (_, _, t, _) in win.writes)
    highlighted = [
        (text, attr)
        for (_, _, text, attr) in win.writes
        if text == "TARGET" and (attr & curses.A_REVERSE)
    ]
    assert highlighted
    assert any(attr & curses.A_BOLD for _, attr in highlighted)

    # F3 wraps from match 25 -> match 2; Shift-F3 (KEY_F15) goes back to 25 -> 12
    gui.handle_key(curses.KEY_F3)
    assert gui.search_match_index == 2
    assert gui.log_scroll_offset <= 2
    gui.handle_key(curses.KEY_F15)
    assert gui.search_match_index == 25
    gui.handle_key(curses.KEY_F15)
    assert gui.search_match_index == 12

    # Backspace edits query live
    gui.handle_key(curses.KEY_BACKSPACE)
    assert gui.search_query == "targe"
    gui.handle_key(ord("t"))
    assert gui.search_query == "target"

    # Enter exits search mode but keeps search_query & highlight active
    gui.handle_key(10)
    assert gui.input_mode == "none"
    assert gui.search_query == "target"
    gui._render()
    assert any(
        text == "TARGET" and (attr & curses.A_REVERSE)
        for (_, _, text, attr) in win.writes
    )

    # F3 outside input mode advances to next match without re-entering modal search mode
    prev_match = gui.search_match_index
    gui.handle_key(curses.KEY_F3)
    assert gui.input_mode == "none"
    assert gui.search_match_index != prev_match

    # Re-enter search mode via '/', then Esc exits search mode and clears query + highlight
    gui.handle_key(ord("/"))
    assert gui.input_mode == "search"
    gui.handle_key(27)
    assert gui.input_mode == "none"
    assert gui.search_query == ""
    assert gui.search_match_index is None
    gui._render()
    assert not any(attr & curses.A_REVERSE for (_, _, _, attr) in win.writes)

    # F3 with an empty search_query opens search input mode
    gui.handle_key(curses.KEY_F3)
    assert gui.input_mode == "search"


def test_live_filter_pipe_delimited_and_esc_clears(monkeypatch):
    """'\\' and F4 open live filter mode, filter Event Stream on every keypress, and Esc restores full stream."""
    import curses

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui._log("Sieve: p=3", "info")
    gui._log("Started Phase 2: DFS", "phase")
    gui._log("unstructured noise line", "info")
    gui._log("Engine error encountered", "error")

    # Open filter mode with '\' and type 'error|DFS'
    gui.handle_key(ord("\\"))
    assert gui.input_mode == "filter"
    for ch in "error|DFS":
        gui.handle_key(ord(ch))
    assert gui.filter_query == "error|DFS"

    gui._render()
    texts = [t for (_, _, t, _) in win.writes]
    assert any("[filter:error|DFS (2/4)]" in t for t in texts)
    assert any("Started Phase 2: DFS" in t for t in texts)
    assert any("Engine error encountered" in t for t in texts)
    assert not any("Sieve: p=3" in t for t in texts)
    assert not any("unstructured noise line" in t for t in texts)
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any("Filter" in t and "error|DFS_" in t for t in footer_writes)

    # Enter keeps filter active and returns to normal mode
    gui.handle_key(13)
    assert gui.input_mode == "none"
    assert gui.filter_query == "error|DFS"

    # F4 re-enters filter mode, Esc clears filter and restores all 4 lines
    gui.handle_key(curses.KEY_F4)
    assert gui.input_mode == "filter"
    gui.handle_key(27)
    assert gui.input_mode == "none"
    assert gui.filter_query == ""

    gui._render()
    texts = [t for (_, _, t, _) in win.writes]
    assert any("Sieve: p=3" in t for t in texts)
    assert any("unstructured noise line" in t for t in texts)
    assert not any("[filter:" in t for t in texts)


def test_modal_input_captures_global_hotkeys(monkeypatch):
    """Typing q, p, l, e, r, s, n, v in search or filter mode appends to query and never triggers dashboard actions."""
    gui, _ = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.run_state = run_gui.RunState.FAILED_ENGINE
    gui.bound_min = 35
    gui.bound_max = 37

    called: list[str] = []
    monkeypatch.setattr(gui, "request_shutdown", lambda *a, **kw: called.append("quit"))
    monkeypatch.setattr(gui, "toggle_pause", lambda *a, **kw: called.append("pause"))
    monkeypatch.setattr(
        gui, "export_diagnostic_snapshot", lambda *a, **kw: called.append("export")
    )

    for trigger, attr_name in ((ord("/"), "search_query"), (ord("\\"), "filter_query")):
        gui.handle_key(trigger)
        for ch in "qplersnv":
            gui.handle_key(ord(ch))
        assert getattr(gui, attr_name) == "qplersnv"
        assert called == []
        assert gui.show_lean_overlay is False
        assert gui.level_filter == "all"
        assert gui.action_queue.empty()
        gui.handle_key(27)


def test_home_end_and_level_filter_cycle(monkeypatch):
    """Home jumps to top with auto_follow=False, End resumes tail, and 'v' cycles all/important/error."""
    import curses

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    for i in range(20):
        gui._log(f"info-row-{i:02d}", "info")
    gui._log("phase-milestone", "phase")
    gui._log("success-milestone", "success")
    gui._log("error-failure", "error")
    gui._log("qp-candidate", "qp")

    # Home jumps to index 0 and disables auto_follow
    gui._render()
    assert gui.auto_follow is True
    assert gui.log_scroll_offset > 0
    gui.handle_key(curses.KEY_HOME)
    assert gui.auto_follow is False
    assert gui.log_scroll_offset == 0

    # End re-enables auto_follow and jumps to tail
    gui.handle_key(curses.KEY_END)
    assert gui.auto_follow is True
    assert gui.log_scroll_offset == 10

    # 'v' cycles all -> important -> error -> all and updates title & scroll bounds immediately
    gui.handle_key(ord("v"))
    assert gui.level_filter == "important"
    assert gui.log_scroll_offset == 0
    gui._render()
    texts = [t for (_, _, t, _) in win.writes]
    assert any("[lvl:important]" in t for t in texts)
    assert any("phase-milestone" in t for t in texts)
    assert any("qp-candidate" in t for t in texts)
    assert not any("info-row-00" in t for t in texts)

    gui.handle_key(ord("v"))
    assert gui.level_filter == "error"
    gui._render()
    texts = [t for (_, _, t, _) in win.writes]
    assert any("[lvl:error]" in t for t in texts)
    assert any("error-failure" in t for t in texts)
    assert not any("phase-milestone" in t for t in texts)

    gui.handle_key(ord("v"))
    assert gui.level_filter == "all"
    gui._render()
    texts = [t for (_, _, t, _) in win.writes]
    assert not any("[lvl:" in t for t in texts)


def test_cli_filter_flag_initializes_live_filter_and_filters_headless_stdout(
    monkeypatch, capsys
):
    """-F / --filter initializes CursesGUI.filter_query and filters headless stdout consistently."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    args_short = run_gui.parse_args(["--headless", "-F", "error|DFS"])
    assert args_short.filter == "error|DFS"
    args_long = run_gui.parse_args(["--headless", "--filter", "phase"])
    assert args_long.filter == "phase"

    gui = run_gui.CursesGUI(stdscr=None, args=args_short)
    assert gui.filter_query == "error|DFS"

    gui._log("Sieve: p=17", "info")
    gui._log("DFS branch 42 evaluated", "info")
    gui._log("Started Phase 1: Sieve", "phase")
    gui._log("Engine error: overflow", "error")

    out = capsys.readouterr().out
    assert "DFS branch 42 evaluated" in out
    assert "Engine error: overflow" in out
    assert "Sieve: p=17" not in out
    assert "Started Phase 1: Sieve" not in out

    # Underlying log_lines buffer still preserves all 4 raw tuples for persistence/snapshot
    assert len(gui.log_lines) == 4
    assert all(len(entry) == 3 for entry in gui.log_lines)


def test_esc_closes_lean_overlay_without_clearing_search_or_filter(monkeypatch):
    """Pressing Esc while show_lean_overlay is True closes it without affecting search_query or filter_query."""
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.search_query = "target"
    gui.filter_query = "error|DFS"
    gui.show_lean_overlay = True

    gui._render()
    texts = [t for (_, _, t, _) in win.writes]
    assert any("l/Esc to close" in t for t in texts)
    assert any("l/Esc=Close Lean" in t for t in texts)

    gui.handle_key(27)
    assert gui.show_lean_overlay is False
    assert gui.search_query == "target"
    assert gui.filter_query == "error|DFS"


def test_lean_log_error_level_visible_under_error_filter(monkeypatch):
    """lean_log lines containing 'error' are logged at level 'error' and pass lvl:error filter."""
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.queue.put(
        {
            "type": "lean_log",
            "text": "UALBF/Core.lean:14:2: error: type mismatch",
        }
    )
    gui.queue.put(
        {
            "type": "lean_log",
            "text": "UALBF/Core.lean:20:0: warning: unused variable",
        }
    )
    gui.queue.put(
        {
            "type": "lean_log",
            "text": "Building UALBF.Core",
        }
    )
    gui._process_queue()

    entries = list(gui.log_lines)
    assert any(
        "type mismatch" in text and level == "error" for _, text, level in entries
    )
    assert any(
        "unused variable" in text and level == "phase" for _, text, level in entries
    )
    assert any(
        "Building UALBF.Core" in text and level == "phase" for _, text, level in entries
    )

    gui.level_filter = "error"
    gui._render()
    layout = gui._compute_layout()
    assert layout.log_panel is not None
    log_y_start = layout.log_panel.y + 1
    log_y_end = layout.log_panel.y + layout.log_panel.h - 1
    log_texts = [t for (y, _, t, _) in win.writes if log_y_start <= y < log_y_end]
    assert any("type mismatch" in t for t in log_texts)
    assert not any("unused variable" in t for t in log_texts)
    assert not any("Building UALBF.Core" in t for t in log_texts)
