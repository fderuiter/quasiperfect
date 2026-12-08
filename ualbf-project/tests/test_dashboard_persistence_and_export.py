"""Dedicated unit tests for dashboard bound history persistence and diagnostic snapshot export."""

import collections
import json
import sys
from pathlib import Path

import pytest

# Ensure rust-engine directory is in sys.path
rust_engine_dir = Path(__file__).parent.parent / "rust-engine"
if str(rust_engine_dir) not in sys.path:
    sys.path.insert(0, str(rust_engine_dir))

import run_gui  # noqa: E402


@pytest.fixture(autouse=True)
def _isolate_dashboard_script_dir(monkeypatch, tmp_path):
    """Isolate run_gui._SCRIPT_DIR so persisted logs/bound_history.json never leaks between tests."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))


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
    gui.C_PFILL = 8
    gui.C_LABEL = 9
    gui.C_BOLD = 10
    gui.C_BLUE = 11
    return gui, win


def test_bound_history_persists_across_restarts_caps_at_100_and_renders_total(
    monkeypatch, tmp_path
):
    """bound_history persists atomically to logs/bound_history.json, caps at 100, and shows total when >3."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    args = run_gui.parse_args(["--headless"])
    gui1 = run_gui.CursesGUI(stdscr=None, args=args)
    assert gui1.bound_history == []

    # Record 105 entries -> capped at 100 on disk and in memory
    for i in range(105):
        gui1._record_bound_history(35 + (i % 5), 37 + (i % 5), f"✓ Run {i}", float(i))

    assert len(gui1.bound_history) == 100
    assert gui1.bound_history[0][2] == "✓ Run 5"
    assert gui1.bound_history[-1][2] == "✓ Run 104"

    history_file = tmp_path / "logs" / "bound_history.json"
    assert history_file.exists()
    assert not list((tmp_path / "logs").glob(".bound_history.*.tmp"))

    # New CursesGUI instance reloads persisted history from disk
    gui2, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    assert len(gui2.bound_history) == 100
    assert gui2.bound_history[0] == (35, 37, "✓ Run 5", 5.0)
    assert gui2.bound_history[-1] == (39, 41, "✓ Run 104", 104.0)

    # Render shows last 3 entries and includes total saved count in section header
    gui2._render()
    rendered_texts = [t for (_, _, t, _) in win.writes]
    assert any("Bound History (last 3 of 100)" in t for t in rendered_texts)
    assert any("✓ Run 102" in t for t in rendered_texts)
    assert any("✓ Run 103" in t for t in rendered_texts)
    assert any("✓ Run 104" in t for t in rendered_texts)
    assert not any("✓ Run 101" in t for t in rendered_texts)


def test_corrupt_bound_history_recovers_cleanly(monkeypatch, tmp_path):
    """Corrupt or malformed logs/bound_history.json falls back to [] and logs a warning without crashing."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    logs_dir = tmp_path / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)
    history_file = logs_dir / "bound_history.json"
    history_file.write_text("{corrupt json", encoding="utf-8")

    args = run_gui.parse_args(["--headless"])
    gui = run_gui.CursesGUI(stdscr=None, args=args)
    assert gui.bound_history == []
    assert any("Failed to load bound history" in text for _, text, _ in gui.log_lines)

    # Non-list JSON root also recovers gracefully
    history_file.write_text(json.dumps({"not": "a list"}), encoding="utf-8")
    gui_obj = run_gui.CursesGUI(stdscr=None, args=args)
    assert gui_obj.bound_history == []
    assert any("expected a JSON list" in text for _, text, _ in gui_obj.log_lines)

    # Mixed valid and malformed entries keep valid ones and warn about skipped items
    history_file.write_text(
        json.dumps(
            [
                {"min": 37, "max": 39, "result": "✓ Complete", "elapsed": 1.5},
                {"min": True, "max": 39, "result": "bad bool", "elapsed": 1.0},
                "not-an-entry",
            ]
        ),
        encoding="utf-8",
    )
    gui_mixed = run_gui.CursesGUI(stdscr=None, args=args)
    assert gui_mixed.bound_history == [(37, 39, "✓ Complete", 1.5)]
    assert any("Skipped 2 malformed" in text for _, text, _ in gui_mixed.log_lines)


def test_export_diagnostic_snapshot_keybinding_and_error_recovery(
    monkeypatch, tmp_path
):
    """Pressing 'e'/'E' exports a complete snapshot atomically, serializes deque log_lines, and handles write errors."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))
    gui, _ = _make_gui_with_window(monkeypatch, height=40, width=100)
    assert isinstance(gui.log_lines, collections.deque)
    gui.run_state = run_gui.RunState.RUNNING_ENGINE
    gui.abundance_pruned = 111
    gui.raycast_pruned = 22
    gui.boundary_pruned = 3
    gui.overflow_count = 4
    gui._record_bound_history(37, 39, "✓ Complete", 12.5)
    gui._log("sample event line", "info")

    # Footer includes e=Export
    assert "e=Export" in gui.get_footer_text()

    # Press 'e' to trigger snapshot export
    gui.handle_key(ord("e"))
    snapshots = sorted((tmp_path / "logs").glob("dashboard_snapshot_*.json"))
    assert len(snapshots) == 1
    assert not list((tmp_path / "logs").glob(".dashboard_snapshot.*.tmp"))

    data = json.loads(snapshots[0].read_text(encoding="utf-8"))
    assert data["state"]["run_state"] == run_gui.RunState.RUNNING_ENGINE.value
    assert data["scope"]["bound_min"] == gui.bound_min
    assert data["scope"]["bound_max"] == gui.bound_max
    assert data["pruning"]["abundance_pruned"] == 111
    assert data["pruning"]["raycast_pruned"] == 22
    assert data["pruning"]["boundary_pruned"] == 3
    assert data["pruning"]["overflow_count"] == 4
    assert "lean_status" in data
    assert data["bound_history"] == [
        {"min": 37, "max": 39, "result": "✓ Complete", "elapsed": 12.5}
    ]
    assert any(entry["text"] == "sample event line" for entry in data["log_lines"])
    assert any(
        "Exported diagnostic snapshot" in text and level == "success"
        for _, text, level in gui.log_lines
    )

    # Simulate os.replace failure -> cleans up temp file, logs error, does not crash
    def fail_replace(_src, _dst):
        raise OSError("disk full")

    monkeypatch.setattr(run_gui.os, "replace", fail_replace)
    gui.log_lines.clear()
    gui.handle_key(ord("E"))
    assert not list((tmp_path / "logs").glob(".dashboard_snapshot.*.tmp"))
    assert any(
        "Snapshot export failed" in text and "disk full" in text and level == "error"
        for _, text, level in gui.log_lines
    )
