"""Pure unit tests for the curses-independent dashboard layout engine."""

import ast
from pathlib import Path

import pytest

from dashboard.layout import (
    COMPACT_HEADER_HEIGHT_THRESHOLD,
    MAIN_PANEL_HEIGHT,
    MIN_HEIGHT,
    MIN_LEAN_OVERLAY_SPLIT_ROWS,
    MIN_LOG_PANEL_HEIGHT,
    MIN_WIDTH,
    NARROW_FOOTER_WIDTH_THRESHOLD,
    compute_dashboard_layout,
    compute_footer_layout,
    compute_footer_text,
    compute_lean_overlay_bounds,
)
from dashboard.lifecycle import RunState

VIEWPORTS = [
    (24, 70),
    (24, 80),
    (28, 90),
    (40, 100),
    (35, 120),
]


def test_layout_module_does_not_import_curses():
    """dashboard/layout.py must remain pure and never import curses."""
    layout_path = Path(__file__).parent.parent / "dashboard" / "layout.py"
    tree = ast.parse(layout_path.read_text(encoding="utf-8"))
    imported_modules: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported_modules.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imported_modules.add(node.module.split(".")[0])
    assert "curses" not in imported_modules


@pytest.mark.parametrize("height,width", [(23, 70), (24, 69), (10, 40), (0, 0)])
def test_too_small_terminals_flagged(height: int, width: int):
    """Terminals smaller than 70x24 return too_small=True with zero visible rows."""
    layout = compute_dashboard_layout(height, width)
    assert layout.too_small is True
    assert layout.main_panel is None
    assert layout.log_panel is None
    assert layout.log_visible_rows == 0
    assert layout.lean_visible_rows == 0


@pytest.mark.parametrize("height,width", VIEWPORTS)
def test_main_panel_rows_and_column_bounds_no_collisions(height: int, width: int):
    """QP Found always precedes divider2, and left/right columns stay strictly bounded."""
    layout = compute_dashboard_layout(
        height,
        width,
        has_throughput_hist=True,
        bound_history_count=3,
    )
    assert layout.too_small is False
    assert layout.main_panel is not None
    main = layout.main_panel

    assert main.h == MAIN_PANEL_HEIGHT
    assert main.phase_y < main.status_y < main.divider1_y
    assert main.divider1_y < main.uptime_y < main.processed_y < main.throughput_y
    assert main.throughput_y < main.eta_y
    assert main.divider1_y < main.scope_y < main.target_y < main.retained_y
    assert main.retained_y < main.sieve_y < main.qp_found_y
    assert main.divider2_y == max(main.eta_y, main.qp_found_y) + 1
    assert main.qp_found_y < main.divider2_y
    assert (
        main.divider2_y
        < main.abundance_y
        < main.active_primes_y
        < main.lean_ffi_y
        < main.scope_notice_y
    )
    assert main.scope_notice_y == main.y + main.h - 2

    # Column bounds must prevent left/right overlap and right border breakage
    assert main.left_col_x == main.x + 2
    assert main.left_col_max_x < main.right_col_x
    assert main.right_col_max_x == main.x + main.w - 1
    assert main.full_row_max_x == main.x + main.w - 1


def test_compact_header_threshold_and_short_terminal_event_stream_priority():
    """Short terminals (h < 28) use a 1-line header and guarantee a >=3-row Event Stream."""
    short = compute_dashboard_layout(
        MIN_HEIGHT,
        MIN_WIDTH,
        has_throughput_hist=True,
        bound_history_count=3,
    )
    assert short.compact_header is True
    assert short.header_h == 1
    assert short.log_panel is not None
    assert short.log_panel.h >= MIN_LOG_PANEL_HEIGHT
    assert short.log_visible_rows >= 1
    assert short.sparkline_y is not None
    # Bound history is deferred on 70x24 when sparkline is active so Event Stream stays visible
    assert short.bound_history_header_y is None
    assert short.bound_history_rows == 0

    # At h == 28, full header returns while Event Stream still retains >=3 rows
    standard = compute_dashboard_layout(
        COMPACT_HEADER_HEIGHT_THRESHOLD,
        90,
        has_throughput_hist=True,
        bound_history_count=3,
    )
    assert standard.compact_header is False
    assert standard.header_h == 5
    assert standard.log_panel is not None
    assert standard.log_panel.h >= MIN_LOG_PANEL_HEIGHT
    assert standard.log_visible_rows >= 1


def test_lean_overlay_layout_compact_vs_standard():
    """Lean overlay uses compact header at 70x24 and reserves 15-row main panel at h >= 30."""
    compact = compute_dashboard_layout(
        24, 70, show_lean_overlay=True, total_lean_theorems=40
    )
    assert compact.compact_header is True
    assert compact.lean_overlay is not None
    assert compact.lean_overlay.y == 1
    assert compact.lean_overlay.visible_rows == 15
    assert compact.main_panel is None
    assert compact.log_panel is None
    assert compact.log_visible_rows == 0

    standard = compute_dashboard_layout(
        40, 100, show_lean_overlay=True, total_lean_theorems=40
    )
    assert standard.compact_header is False
    assert standard.lean_overlay is not None
    assert standard.lean_overlay.y == 6
    assert standard.lean_overlay.visible_rows == 11
    assert standard.main_panel is not None
    assert standard.main_panel.y == 24
    assert standard.main_panel.y + standard.main_panel.h == standard.footer_y
    assert standard.log_panel is None

    max_h, vis = compute_lean_overlay_bounds(6, 40)
    assert (max_h, vis) == (18, 11)


def test_lean_overlay_split_budget_never_collapses_below_minimum_rows():
    """Heights 24..50 never drop Lean overlay below MIN_LEAN_OVERLAY_SPLIT_ROWS; h=30 stays full-height."""
    for height in range(24, 51):
        layout = compute_dashboard_layout(
            height, 100, show_lean_overlay=True, total_lean_theorems=40
        )
        assert layout.lean_overlay is not None
        assert layout.lean_overlay.visible_rows >= MIN_LEAN_OVERLAY_SPLIT_ROWS
        if layout.main_panel is not None:
            assert layout.main_panel.h == MAIN_PANEL_HEIGHT
            assert (
                layout.lean_overlay.y + layout.lean_overlay.panel_h
                <= layout.main_panel.y
            )
            assert layout.main_panel.y + layout.main_panel.h <= layout.footer_y

    # At height 30, split mode would only leave 1 theorem row (< 5), so stay full-height (16 rows)
    h30 = compute_dashboard_layout(
        30, 100, show_lean_overlay=True, total_lean_theorems=40
    )
    assert h30.compact_header is False
    assert h30.lean_overlay is not None
    assert h30.lean_overlay.y == 6
    assert h30.lean_overlay.visible_rows == 16
    assert h30.main_panel is None
    assert compute_lean_overlay_bounds(6, 30) == (23, 16)

    # At height 33, split mode would leave 4 rows (< 5), so still full-height (19 rows)
    h33 = compute_dashboard_layout(
        33, 100, show_lean_overlay=True, total_lean_theorems=40
    )
    assert h33.lean_overlay is not None
    assert h33.lean_overlay.visible_rows == 19
    assert h33.main_panel is None

    # At height 34, split mode leaves exactly 5 theorem rows -> split activates with 15-row main panel
    h34 = compute_dashboard_layout(
        34, 100, show_lean_overlay=True, total_lean_theorems=40
    )
    assert h34.lean_overlay is not None
    assert h34.lean_overlay.visible_rows == 5
    assert h34.main_panel is not None
    assert h34.main_panel.h == MAIN_PANEL_HEIGHT
    assert h34.main_panel.y + h34.main_panel.h == h34.footer_y


@pytest.mark.parametrize("width", [70, 80, 90, 100, 120])
@pytest.mark.parametrize("state", list(RunState))
@pytest.mark.parametrize("can_raise", [False, True])
@pytest.mark.parametrize("paused", [False, True])
def test_footer_layout_never_collides_with_timestamp(
    width: int, state: RunState, can_raise: bool, paused: bool
):
    """Footer text always leaves at least one space before the clock across all states and widths."""
    ts = " 12:34:56 "
    fl = compute_footer_layout(
        24,
        width,
        state,
        timestamp=ts,
        paused=paused,
        can_raise_bounds=can_raise,
        log_visible_rows=1,
        max_exp=43,
    )
    assert fl.timestamp_x == width - len(ts) - 1
    assert fl.text_x + len(fl.text) <= fl.max_text_w
    assert fl.text_x + len(fl.text) < fl.timestamp_x
    if state != RunState.SHUTTING_DOWN:
        assert "e=Export" in fl.text
        if width < NARROW_FOOTER_WIDTH_THRESHOLD or not (
            state == RunState.COMPLETED and can_raise
        ):
            assert "q=Quit" in fl.text
        else:
            assert "'q' to quit" in fl.text
    if state in (RunState.FAILED_LEAN, RunState.FAILED_ENGINE):
        assert "r=Retry" in fl.text
        if can_raise:
            assert "s=Skip" in fl.text


def test_footer_omits_scroll_hint_when_log_panel_has_zero_rows():
    """Running and paused footers omit ↑/↓/j/k=Scroll whenever log_visible_rows == 0."""
    for paused in (False, True):
        with_logs = compute_footer_text(
            RunState.RUNNING_ENGINE,
            width=100,
            paused=paused,
            log_visible_rows=2,
        )
        without_logs = compute_footer_text(
            RunState.RUNNING_ENGINE,
            width=100,
            paused=paused,
            log_visible_rows=0,
        )
        assert "↑/↓/j/k=Scroll" in with_logs
        assert "↑/↓/j/k=Scroll" not in without_logs
        assert "/=Search" in with_logs
        assert "\\=Filter" in with_logs
        assert "/=Search" not in without_logs
        assert "\\=Filter" not in without_logs
        assert "q=Quit" in without_logs


@pytest.mark.parametrize("width", [70, 80, 90, 100, 120])
@pytest.mark.parametrize("mode", ["search", "filter"])
@pytest.mark.parametrize(
    "query",
    ["", "error|DFS", "a" * 90 + "TAIL"],
)
def test_footer_modal_prompt_never_collides_with_timestamp(
    width: int, mode: str, query: str
):
    """Modal search and filter prompts fit before the clock and preserve the typed tail."""
    ts = " 12:34:56 "
    fl = compute_footer_layout(
        24,
        width,
        RunState.RUNNING_ENGINE,
        timestamp=ts,
        log_visible_rows=1,
        input_mode=mode,
        input_query=query,
    )
    assert fl.timestamp_x == width - len(ts) - 1
    assert fl.text_x + len(fl.text) <= fl.max_text_w
    assert fl.text_x + len(fl.text) < fl.timestamp_x
    expected_label = "Search" if mode == "search" else "Filter"
    assert expected_label in fl.text
    if query.endswith("TAIL"):
        assert "TAIL_" in fl.text
    else:
        assert f"{query}_" in fl.text


@pytest.mark.parametrize("width", range(70, 121))
@pytest.mark.parametrize("state", [RunState.FAILED_LEAN, RunState.FAILED_ENGINE])
@pytest.mark.parametrize("can_raise", [False, True])
@pytest.mark.parametrize("log_rows", [0, 1])
def test_failure_footers_include_lean_and_scroll_hints_without_clipping(
    width: int, state: RunState, can_raise: bool, log_rows: int
):
    """FAILED_LEAN and FAILED_ENGINE footers include l=Lean and scroll hints and stay < max_text_w across 70..120."""
    ts = " 12:34:56 "
    raw = compute_footer_text(
        state,
        width=width,
        can_raise_bounds=can_raise,
        log_visible_rows=log_rows,
    )
    fl = compute_footer_layout(
        24,
        width,
        state,
        timestamp=ts,
        can_raise_bounds=can_raise,
        log_visible_rows=log_rows,
    )
    assert len(raw) < fl.max_text_w
    assert fl.text == raw
    assert fl.text_x + len(fl.text) < fl.timestamp_x
    assert "l=Lean" in fl.text
    assert "r=Retry" in fl.text
    if can_raise:
        assert "s=Skip" in fl.text
    has_scroll = any(tok in fl.text for tok in ("j/k", "↑/↓"))
    assert has_scroll is (log_rows > 0)


def test_lean_overlay_footer_advertises_l_and_esc_and_toast_priority():
    """Lean overlay footer advertises l/Esc, and toast_text yields only to SHUTTING_DOWN and modal prompts."""
    for width in (70, 100):
        overlay_text = compute_footer_text(
            RunState.RUNNING_ENGINE,
            width=width,
            show_lean_overlay=True,
        )
        assert "l/Esc" in overlay_text

    toast = " ✓ Saved logs/dashboard_snapshot_20261209_120000.json "
    fl_toast = compute_footer_layout(
        24,
        70,
        RunState.FAILED_LEAN,
        timestamp=" 12:34:56 ",
        show_lean_overlay=True,
        toast_text=toast,
    )
    assert "logs/dashboard_snapshot_20261209_120000.json" in fl_toast.text
    assert fl_toast.text_x + len(fl_toast.text) < fl_toast.timestamp_x

    fl_search = compute_footer_layout(
        24,
        70,
        RunState.RUNNING_ENGINE,
        timestamp=" 12:34:56 ",
        input_mode="search",
        input_query="err",
        toast_text=toast,
    )
    assert "Search: err_" in fl_search.text

    fl_shutdown = compute_footer_layout(
        24,
        70,
        RunState.SHUTTING_DOWN,
        timestamp=" 12:34:56 ",
        toast_text=toast,
    )
    assert "Shutting down" in fl_shutdown.text
