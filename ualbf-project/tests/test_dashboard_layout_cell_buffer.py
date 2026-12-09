"""Off-screen 2D cell-buffer integration tests for the responsive dashboard layout."""

from __future__ import annotations

import sys

import pytest
import run_gui


@pytest.fixture(autouse=True)
def _isolate_dashboard_script_dir(monkeypatch, tmp_path):
    """Isolate run_gui._SCRIPT_DIR so persisted logs/bound_history.json never leaks between tests."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))


class _CellBufferWindow:
    """2D character cell buffer simulating curses overwrite semantics."""

    def __init__(self, height: int, width: int):
        self.height = height
        self.width = width
        self.grid: list[list[str]] = [[" "] * width for _ in range(height)]
        self.cleared = False
        self.refreshed = False

    def getmaxyx(self):
        return (self.height, self.width)

    def erase(self):
        self.grid = [[" "] * self.width for _ in range(self.height)]

    def clear(self):
        self.cleared = True
        self.erase()

    def refresh(self):
        self.refreshed = True

    def addstr(self, y: int, x: int, text: str, attr: int = 0):
        del attr
        if y < 0 or y >= self.height:
            return
        for idx, ch in enumerate(text):
            col = x + idx
            if 0 <= col < self.width:
                self.grid[y][col] = ch

    def row_text(self, y: int) -> str:
        return "".join(self.grid[y])

    def lines(self) -> list[str]:
        return ["".join(row) for row in self.grid]


def _make_gui_with_cell_buffer(monkeypatch, height: int, width: int):
    """Instantiate CursesGUI in headless mode and attach a 2D cell-buffer window."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.setattr(sys, "argv", ["run_gui.py", "--headless"])
    args = run_gui.parse_args()

    gui = run_gui.CursesGUI(stdscr=None, args=args)
    buf = _CellBufferWindow(height, width)
    gui.stdscr = buf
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
    return gui, buf


def _assert_box_vertical_borders_intact(
    buf: _CellBufferWindow, top_y: int, left_x: int, box_w: int, box_h: int
) -> None:
    right_x = left_x + box_w - 1
    assert buf.grid[top_y][left_x] == "╭"
    assert buf.grid[top_y][right_x] == "╮"
    assert buf.grid[top_y + box_h - 1][left_x] == "╰"
    assert buf.grid[top_y + box_h - 1][right_x] == "╯"
    for row_y in range(top_y + 1, top_y + box_h - 1):
        left_ch = buf.grid[row_y][left_x]
        right_ch = buf.grid[row_y][right_x]
        assert left_ch in ("│", "├"), f"Row {row_y} left border broken: {left_ch!r}"
        assert right_ch in ("│", "┤"), f"Row {row_y} right border broken: {right_ch!r}"


def test_cell_buffer_qp_found_borders_and_event_stream_across_viewports(monkeypatch):
    """Verify QP Found visibility, intact borders, and Event Stream math at 70x24..120x35."""
    viewports = [(24, 70), (24, 80), (28, 90), (40, 100), (35, 120)]
    long_scope = "p < 250000000, e <= 16 (non-exhaustive — extended prototype scope)"

    for height, width in viewports:
        for custom_scope in (None, long_scope):
            gui, buf = _make_gui_with_cell_buffer(
                monkeypatch, height=height, width=width
            )
            gui.qp_found = 7
            gui.processed_text = "999,888,777,666,555"
            gui.rate_text = "123,456,789/s"
            gui.status_text = (
                "Running Fused DFS Construction & Ray-Casting across 16 workers"
            )
            if custom_scope is not None:
                gui.search_scope_status = custom_scope
            gui.throughput_hist = [10.0, 20.0, 35.0, 50.0, 42.0]
            gui.bound_history = [(35, 37, "✓ Done", 12.0)]
            for i in range(25):
                gui._log(f"stream-entry-{i:02d}", "info")

            gui._render()
            layout = gui._compute_layout(height, width)
            assert layout.main_panel is not None
            assert layout.log_panel is not None

            # QP Found with its numeric value must be unobstructed in the final cell grid
            qp_row = buf.row_text(layout.main_panel.qp_found_y)
            assert "QP Found" in qp_row
            assert "7" in qp_row

            # Main box and Event Stream borders must be completely intact
            _assert_box_vertical_borders_intact(
                buf,
                layout.main_panel.y,
                layout.main_panel.x,
                layout.main_panel.w,
                layout.main_panel.h,
            )
            _assert_box_vertical_borders_intact(
                buf,
                layout.log_panel.y,
                layout.log_panel.x,
                layout.log_panel.w,
                layout.log_panel.h,
            )

            # Event Stream must have log_h >= 3 and rendered log lines matching _log_panel_visible_rows()
            assert layout.log_panel.h >= 3
            rendered_log_rows = sum(
                1
                for row_y in range(
                    layout.log_panel.y + 1,
                    layout.log_panel.y + layout.log_panel.h - 1,
                )
                if "stream-entry-" in buf.row_text(row_y)
            )
            assert rendered_log_rows >= 1
            assert rendered_log_rows == gui._log_panel_visible_rows()


def test_cell_buffer_pruning_metrics_and_bound_history_header_clipped(monkeypatch):
    """Verify merged RaycastPrune/BoundaryPrune metrics adapt compactly at 70/80 cols and keep full labels at 100 cols."""
    for height, width in ((24, 70), (24, 80), (40, 100)):
        gui, buf = _make_gui_with_cell_buffer(monkeypatch, height=height, width=width)
        gui.abundance_pruned = 123_456_789
        gui.raycast_pruned = 98_765_432
        gui.boundary_pruned = 11_223_344
        gui.throughput_hist = []
        gui.bound_history = [
            (35, 37, "✓ Done", 10.0),
            (37, 39, "✓ Done", 11.0),
            (39, 41, "✓ Done", 12.0),
            (41, 43, "✓ Done", 13.0),
            (43, 45, "✓ Done", 14.0),
        ]
        gui._render()

        layout = gui._compute_layout(height, width)
        assert layout.main_panel is not None
        _assert_box_vertical_borders_intact(
            buf,
            layout.main_panel.y,
            layout.main_panel.x,
            layout.main_panel.w,
            layout.main_panel.h,
        )
        prune_row = buf.row_text(layout.main_panel.abundance_y)
        if width >= 100:
            assert "AbundancePrune: 123,456,789" in prune_row
            assert "RaycastPrune: 98,765,432" in prune_row
            assert "BoundaryPrune: 11,223,344" in prune_row
        else:
            assert "Abund: 123,456,789" in prune_row
            assert "Ray: 98,765,432" in prune_row
            assert "Bound: 11,223,344" in prune_row

        assert layout.bound_history_header_y is not None
        assert layout.bound_history_rows >= 1
        header_row = buf.row_text(layout.bound_history_header_y)
        assert f"last {layout.bound_history_rows} of 5" in header_row


def test_cell_buffer_narrow_non_exhaustive_scope_and_large_pruning_counts(monkeypatch):
    """At 70x24 and 80x24, non-exhaustive warnings and abbreviated huge pruning counts stay intact."""
    for width in (70, 80):
        for done_state in (False, True):
            gui, buf = _make_gui_with_cell_buffer(monkeypatch, height=24, width=width)
            gui.search_exhaustive = False
            gui.scope_sieve_limit = 250_000
            gui.scope_max_exponent = 4
            gui.abundance_pruned = 123_456_789_012
            gui.raycast_pruned = 98_765_432_109
            gui.boundary_pruned = 11_223_344_556
            if done_state:
                gui.engine_done = True
                gui.run_state = run_gui.RunState.COMPLETED
                gui.search_scope_status = "10^37..10^43 (non-exhaustive)"
            else:
                gui.search_scope_status = "p < 250000, e <= 4 (non-exhaustive)"

            gui._render()
            layout = gui._compute_layout(24, width)
            assert layout.main_panel is not None
            _assert_box_vertical_borders_intact(
                buf,
                layout.main_panel.y,
                layout.main_panel.x,
                layout.main_panel.w,
                layout.main_panel.h,
            )

            scope_row = buf.row_text(layout.main_panel.scope_y)
            assert "Search Scope:" in scope_row
            assert "non-exhaustive" in scope_row

            bottom_scope_row = buf.row_text(layout.main_panel.scope_notice_y)
            assert "non-exhaustive" in bottom_scope_row
            assert "no lower bound established" in bottom_scope_row

            prune_row = buf.row_text(layout.main_panel.abundance_y)
            if width == 70:
                assert "Abund: 123B" in prune_row
                assert "Ray: 98.8B" in prune_row
                assert "Bound: 11.2B" in prune_row
            else:
                assert "Abund: 123,456,789,012" in prune_row
                assert "Ray: 98,765,432,109" in prune_row
                assert "Bound: 11,223,344,556" in prune_row


def test_cell_buffer_lean_overlay_borders_intact_across_viewports(monkeypatch):
    """Verify Lean overlay borders remain intact at 70x24, 80x30 (full-height), and 100x40 (split)."""
    long_theorems = [
        (
            f"very_long_theorem_identifier_number_{i:02d}_extra",
            f"UALBF/Mod/T{i:02d}.lean",
        )
        for i in range(25)
    ]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", long_theorems)

    for height, width in ((24, 70), (24, 80), (30, 80), (40, 100)):
        gui, buf = _make_gui_with_cell_buffer(monkeypatch, height=height, width=width)
        gui.show_lean_overlay = True
        gui.lean_status.build_ok = True
        gui.lean_status.theorems = {name: "verified" for name, _ in long_theorems}
        gui.lean_status.verified_logic_hash = "deadbeef" * 8
        gui._render()

        layout = gui._compute_layout(height, width)
        assert layout.lean_overlay is not None
        assert layout.lean_overlay.visible_rows >= 5
        _assert_box_vertical_borders_intact(
            buf,
            layout.lean_overlay.y,
            layout.lean_overlay.x,
            layout.lean_overlay.w,
            layout.lean_overlay.panel_h,
        )
        if height == 30:
            assert layout.lean_overlay.visible_rows == 16
            assert layout.main_panel is None
            assert "[1-16/25]" in buf.row_text(layout.lean_overlay.y)
        if layout.main_panel is not None:
            _assert_box_vertical_borders_intact(
                buf,
                layout.main_panel.y,
                layout.main_panel.x,
                layout.main_panel.w,
                layout.main_panel.h,
            )
        assert gui._log_panel_visible_rows() == 0


def test_cell_buffer_footer_clock_separation_all_run_states(monkeypatch):
    """At 70 and 80 columns across all RunStates, e=Export, q=Quit, and clock stay separated."""
    monkeypatch.setattr(
        "dashboard.rendering.time_utils.get_current_timestamp",
        lambda fmt="%H:%M:%S": " 12:34:56 " if fmt.startswith(" ") else "12:34:56",
    )

    for width in (70, 80):
        for state in run_gui.RunState:
            for can_raise in (False, True):
                for paused in (False, True):
                    gui, buf = _make_gui_with_cell_buffer(
                        monkeypatch, height=24, width=width
                    )
                    gui.run_state = state
                    gui.paused = paused
                    if can_raise:
                        gui.bound_min = 35
                        gui.bound_max = 37
                    else:
                        gui.bound_max = run_gui._MAX_EXP
                    gui._render()

                    footer_row = buf.row_text(23)
                    clock_idx = footer_row.find("12:34:56")
                    assert clock_idx > 0, f"Clock missing in footer: {footer_row!r}"
                    assert footer_row[clock_idx - 1] == " "
                    if state != run_gui.RunState.SHUTTING_DOWN:
                        assert "e=Export" in footer_row, (
                            f"e=Export missing for {state} at w={width}: {footer_row!r}"
                        )
                        quit_idx = footer_row.find("q=Quit")
                        assert quit_idx != -1, (
                            f"q=Quit missing for {state} at w={width}: {footer_row!r}"
                        )
                        assert quit_idx + len("q=Quit") < clock_idx
                        assert " " in footer_row[quit_idx + len("q=Quit") : clock_idx]


def test_cell_buffer_search_and_filter_modes_across_70x24_and_100x40(monkeypatch):
    """Verify borders, Event Stream visibility, and footer clock separation in search/filter modes."""
    monkeypatch.setattr(
        "dashboard.rendering.time_utils.get_current_timestamp",
        lambda fmt="%H:%M:%S": " 12:34:56 " if fmt.startswith(" ") else "12:34:56",
    )

    for height, width in ((24, 70), (40, 100)):
        gui, buf = _make_gui_with_cell_buffer(monkeypatch, height=height, width=width)
        gui._log("Sieve: p=5", "info")
        gui._log("Started Phase 2: DFS", "phase")
        gui._log("Engine error: test", "error")

        # Active live filter + search highlight in modal prompt
        gui.handle_key(ord("\\"))
        for ch in "error|DFS":
            gui.handle_key(ord(ch))
        gui.handle_key(10)
        gui.handle_key(ord("/"))
        for ch in "DFS":
            gui.handle_key(ord(ch))

        gui._render()
        layout = gui._compute_layout(height, width)
        assert layout.log_panel is not None
        assert layout.log_panel.h >= 3
        assert layout.log_visible_rows >= 1
        _assert_box_vertical_borders_intact(
            buf,
            layout.log_panel.y,
            layout.log_panel.x,
            layout.log_panel.w,
            layout.log_panel.h,
        )

        footer_row = buf.row_text(height - 1)
        clock_idx = footer_row.find("12:34:56")
        assert clock_idx > 0
        assert footer_row[clock_idx - 1] == " "
        assert "Search: DFS_" in footer_row[:clock_idx]
