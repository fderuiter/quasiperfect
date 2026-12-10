"""Pure, curses-independent responsive layout engine for the UALBF dashboard."""

from __future__ import annotations

from dataclasses import dataclass

from dashboard.lifecycle import RunState

MIN_WIDTH = 70
MIN_HEIGHT = 24
COMPACT_HEADER_HEIGHT_THRESHOLD = 28
LEAN_OVERLAY_SPLIT_HEIGHT_THRESHOLD = 30
MIN_LEAN_OVERLAY_SPLIT_ROWS = 5
NARROW_FOOTER_WIDTH_THRESHOLD = 95
FULL_HEADER_LINES = 5
MAIN_PANEL_HEIGHT = 15
LEAN_OVERLAY_CHROME_ROWS = 7
MIN_LOG_PANEL_HEIGHT = 3


@dataclass(frozen=True, slots=True)
class MainPanelLayout:
    """Explicit row and column geometry for the main Engine Dashboard box."""

    y: int
    x: int
    w: int
    h: int
    left_col_x: int
    left_col_max_x: int
    right_col_x: int
    right_col_max_x: int
    full_row_max_x: int
    phase_y: int
    status_y: int
    divider1_y: int
    uptime_y: int
    processed_y: int
    throughput_y: int
    eta_y: int
    scope_y: int
    target_y: int
    retained_y: int
    sieve_y: int
    qp_found_y: int
    divider2_y: int
    abundance_y: int
    active_primes_y: int
    lean_ffi_y: int
    scope_notice_y: int


@dataclass(frozen=True, slots=True)
class LeanOverlayLayout:
    """Geometry for the Lean 4 Proof Status overlay panel."""

    y: int
    x: int
    w: int
    max_panel_h: int
    visible_rows: int
    panel_h: int


@dataclass(frozen=True, slots=True)
class LogPanelLayout:
    """Geometry for the Event Stream log panel."""

    y: int
    x: int
    w: int
    h: int
    visible_rows: int


@dataclass(frozen=True, slots=True)
class FooterLayout:
    """Geometry and text for the bottom status/keybinding bar and clock."""

    y: int
    text: str
    text_x: int
    max_text_w: int
    timestamp: str
    timestamp_x: int


@dataclass(frozen=True, slots=True)
class DashboardLayout:
    """Complete responsive frame layout shared by rendering and scroll math."""

    height: int
    width: int
    too_small: bool
    compact_header: bool
    header_y: int
    header_h: int
    lean_status_y: int | None
    lean_overlay: LeanOverlayLayout | None
    main_panel: MainPanelLayout | None
    progress_y: int | None
    bar_w: int
    sparkline_y: int | None
    bound_history_header_y: int | None
    bound_history_rows: int
    log_panel: LogPanelLayout | None
    footer_y: int

    @property
    def log_visible_rows(self) -> int:
        """Return the exact number of visible log rows allocated for Event Stream."""
        return self.log_panel.visible_rows if self.log_panel is not None else 0

    @property
    def lean_visible_rows(self) -> int:
        """Return the number of visible theorem rows allocated for the Lean overlay."""
        return self.lean_overlay.visible_rows if self.lean_overlay is not None else 0


def _can_split_lean_overlay(y: int, height: int) -> bool:
    """Return True when split mode leaves at least MIN_LEAN_OVERLAY_SPLIT_ROWS theorem rows."""
    available_h = max(0, height - y - 1)
    split_visible_rows = available_h - MAIN_PANEL_HEIGHT - LEAN_OVERLAY_CHROME_ROWS
    return split_visible_rows >= MIN_LEAN_OVERLAY_SPLIT_ROWS


def compute_lean_overlay_bounds(y: int, height: int) -> tuple[int, int]:
    """Return (max_panel_h, visible_rows) for the Lean overlay starting at row y."""
    available_h = max(0, height - y - 1)
    if _can_split_lean_overlay(y, height):
        max_panel_h = max(0, available_h - MAIN_PANEL_HEIGHT)
    else:
        max_panel_h = available_h
    visible_rows = max(0, max_panel_h - LEAN_OVERLAY_CHROME_ROWS)
    return max_panel_h, visible_rows


def _build_main_panel_layout(y: int, width: int) -> MainPanelLayout:
    """Build explicit row and column bounds for the main Engine Dashboard box."""
    panel_x = 1
    panel_w = width - 2
    right_border_x = panel_x + panel_w - 1
    left_col_x = panel_x + 2
    right_col_x = panel_x + max(34, panel_w // 2)
    left_col_max_x = max(left_col_x, right_col_x - 1)

    phase_y = y + 1
    status_y = y + 2
    divider1_y = y + 3

    uptime_y = y + 4
    processed_y = y + 5
    throughput_y = y + 6
    eta_y = y + 7
    left_end = eta_y

    scope_y = y + 4
    target_y = y + 5
    retained_y = y + 6
    sieve_y = y + 7
    qp_found_y = y + 8
    right_end = qp_found_y

    divider2_y = max(left_end, right_end) + 1
    abundance_y = divider2_y + 1
    active_primes_y = divider2_y + 2
    lean_ffi_y = divider2_y + 3
    scope_notice_y = divider2_y + 4
    panel_h = (scope_notice_y - y) + 2  # bottom border sits at scope_notice_y + 1

    return MainPanelLayout(
        y=y,
        x=panel_x,
        w=panel_w,
        h=panel_h,
        left_col_x=left_col_x,
        left_col_max_x=left_col_max_x,
        right_col_x=right_col_x,
        right_col_max_x=right_border_x,
        full_row_max_x=right_border_x,
        phase_y=phase_y,
        status_y=status_y,
        divider1_y=divider1_y,
        uptime_y=uptime_y,
        processed_y=processed_y,
        throughput_y=throughput_y,
        eta_y=eta_y,
        scope_y=scope_y,
        target_y=target_y,
        retained_y=retained_y,
        sieve_y=sieve_y,
        qp_found_y=qp_found_y,
        divider2_y=divider2_y,
        abundance_y=abundance_y,
        active_primes_y=active_primes_y,
        lean_ffi_y=lean_ffi_y,
        scope_notice_y=scope_notice_y,
    )


def compute_dashboard_layout(
    height: int,
    width: int,
    *,
    show_lean_overlay: bool = False,
    total_lean_theorems: int = 0,
    has_throughput_hist: bool = False,
    bound_history_count: int = 0,
    full_header_lines: int = FULL_HEADER_LINES,
) -> DashboardLayout:
    """Compute a complete responsive dashboard layout without importing curses."""
    footer_y = max(0, height - 1)
    if height < MIN_HEIGHT or width < MIN_WIDTH:
        return DashboardLayout(
            height=height,
            width=width,
            too_small=True,
            compact_header=True,
            header_y=0,
            header_h=0,
            lean_status_y=None,
            lean_overlay=None,
            main_panel=None,
            progress_y=None,
            bar_w=0,
            sparkline_y=None,
            bound_history_header_y=None,
            bound_history_rows=0,
            log_panel=None,
            footer_y=footer_y,
        )

    compact_header = height < COMPACT_HEADER_HEIGHT_THRESHOLD
    header_y = 0
    header_h = 1 if compact_header else full_header_lines
    body_y = header_y + header_h + (0 if compact_header else 1)

    panel_x = 1
    panel_w = width - 2
    bar_w = panel_w - 12

    if show_lean_overlay:
        can_split = _can_split_lean_overlay(body_y, height)
        max_panel_h, visible_rows = compute_lean_overlay_bounds(body_y, height)
        shown_theorems = min(max(0, total_lean_theorems), visible_rows)
        overlay_panel_h = min(max_panel_h, shown_theorems + LEAN_OVERLAY_CHROME_ROWS)
        lean_overlay = LeanOverlayLayout(
            y=body_y,
            x=panel_x,
            w=panel_w,
            max_panel_h=max_panel_h,
            visible_rows=visible_rows,
            panel_h=overlay_panel_h,
        )
        main_panel: MainPanelLayout | None = None
        progress_y: int | None = None
        if can_split:
            main_y = body_y + overlay_panel_h
            if main_y + MAIN_PANEL_HEIGHT <= footer_y:
                main_panel = _build_main_panel_layout(main_y, width)
                candidate_progress_y = main_panel.y + main_panel.h
                if candidate_progress_y < footer_y and bar_w > 10:
                    progress_y = candidate_progress_y
        return DashboardLayout(
            height=height,
            width=width,
            too_small=False,
            compact_header=compact_header,
            header_y=header_y,
            header_h=header_h,
            lean_status_y=None,
            lean_overlay=lean_overlay,
            main_panel=main_panel,
            progress_y=progress_y,
            bar_w=bar_w,
            sparkline_y=None,
            bound_history_header_y=None,
            bound_history_rows=0,
            log_panel=None,
            footer_y=footer_y,
        )

    lean_status_y = body_y
    main_panel = _build_main_panel_layout(lean_status_y + 1, width)
    cursor_y = main_panel.y + main_panel.h

    progress_y = None
    if cursor_y < footer_y and bar_w > 10:
        progress_y = cursor_y
        cursor_y += 1

    # Prioritize a minimum 3-row Event Stream panel before optional sparkline
    # or bound-history rows so short terminals (e.g. 70x24) always show logs.
    remaining = max(0, footer_y - cursor_y)
    optional_budget = max(0, remaining - MIN_LOG_PANEL_HEIGHT)

    sparkline_y: int | None = None
    if has_throughput_hist and bar_w > 10 and optional_budget >= 1:
        sparkline_y = cursor_y
        cursor_y += 1
        optional_budget -= 1

    bound_history_header_y: int | None = None
    bound_history_rows = 0
    if bound_history_count > 0 and optional_budget >= 2:
        desired_entries = min(3, bound_history_count)
        if not compact_header and optional_budget >= desired_entries + 2:
            cursor_y += 1
            optional_budget -= 1
        bound_history_header_y = cursor_y
        cursor_y += 1
        optional_budget -= 1
        bound_history_rows = min(desired_entries, optional_budget)
        cursor_y += bound_history_rows
        optional_budget -= bound_history_rows

    log_y = cursor_y
    log_h = footer_y - log_y
    log_panel: LogPanelLayout | None = None
    if log_h >= MIN_LOG_PANEL_HEIGHT:
        log_panel = LogPanelLayout(
            y=log_y,
            x=panel_x,
            w=panel_w,
            h=log_h,
            visible_rows=max(0, log_h - 2),
        )

    return DashboardLayout(
        height=height,
        width=width,
        too_small=False,
        compact_header=compact_header,
        header_y=header_y,
        header_h=header_h,
        lean_status_y=lean_status_y,
        lean_overlay=None,
        main_panel=main_panel,
        progress_y=progress_y,
        bar_w=bar_w,
        sparkline_y=sparkline_y,
        bound_history_header_y=bound_history_header_y,
        bound_history_rows=bound_history_rows,
        log_panel=log_panel,
        footer_y=footer_y,
    )


def compute_footer_text(
    run_state: RunState,
    *,
    width: int,
    paused: bool = False,
    show_lean_overlay: bool = False,
    can_raise_bounds: bool = False,
    log_visible_rows: int = 1,
    max_exp: int = 43,
    input_mode: str = "none",
    input_query: str = "",
    toast_text: str = "",
) -> str:
    """Return state-specific footer keybinding hints, toast, or modal search/filter prompt."""
    narrow = width < NARROW_FOOTER_WIDTH_THRESHOLD
    if run_state == RunState.SHUTTING_DOWN:
        if narrow:
            return " Shutting down... terminating processes... "
        return " Shutting down... terminating active processes... "
    if input_mode == "search":
        if narrow:
            return f" Search: {input_query}_ [F3/Enter/Esc] "
        return (
            f" Search: {input_query}_  (F3/Shift-F3=Next/Prev  Enter=Keep  Esc=Cancel) "
        )
    if input_mode == "filter":
        if narrow:
            return f" Filter: {input_query}_ [Enter/Esc] "
        return f" Filter (|): {input_query}_  (Enter=Apply  Esc=Clear) "
    if toast_text:
        return toast_text if toast_text.startswith(" ") else f" {toast_text} "
    if show_lean_overlay:
        if narrow:
            return " q=Quit  l/Esc=Close Lean  ↑/↓/j/k=Scroll "
        return " q=Quit  l/Esc=Close Lean  ↑/↓/j/k/PgUp/PgDn=Scroll "
    if run_state == RunState.COMPLETED:
        if can_raise_bounds:
            if narrow:
                return " Search complete.  r=Raise  e=Export  q=Quit "
            return " Search complete. Press 'r' to raise bounds & re-run, 'q' to quit.  e=Export "
        if narrow:
            return f" Complete (10^{max_exp} ceiling).  e=Export  q=Quit "
        return f" Search complete (10^{max_exp} ceiling reached).  e=Export  q=Quit "
    if run_state == RunState.FAILED_LEAN:
        if can_raise_bounds:
            if width < 100:
                scroll = " j/k" if log_visible_rows > 0 else ""
                return f" Lean failed. r=Retry s=Skip e=Export q=Quit l=Lean{scroll} "
            if width < 112:
                scroll = " ↑/↓" if log_visible_rows > 0 else ""
                return f" Lean build failed r=Retry same bounds s=Skip & raise bounds e=Export q=Quit l=Lean{scroll}"
            scroll = " ↑/↓/j/k=Scroll" if log_visible_rows > 0 else ""
            return f" Lean build failed. r=Retry same bounds s=Skip & raise bounds e=Export q=Quit l=Lean{scroll}"
        if narrow:
            scroll = " ↑/↓/j/k" if log_visible_rows > 0 else ""
            return f" Lean failed. r=Retry e=Export q=Quit l=Lean{scroll} "
        scroll = "  ↑/↓/j/k=Scroll" if log_visible_rows > 0 else ""
        return f" Lean build failed. r=Retry same bounds  e=Export  q=Quit  l=Lean{scroll} "
    if run_state == RunState.FAILED_ENGINE:
        if can_raise_bounds:
            if width < 100:
                scroll = " j/k" if log_visible_rows > 0 else ""
                return f" Engine failed. r=Retry s=Skip e=Export q=Quit l=Lean{scroll}"
            if width < 112:
                scroll = " ↑/↓" if log_visible_rows > 0 else ""
                return f" Engine failed r=Retry same bounds s=Skip & raise bounds e=Export q=Quit l=Lean{scroll} "
            scroll = " ↑/↓/j/k=Scroll" if log_visible_rows > 0 else ""
            return f" Engine failed. r=Retry same bounds s=Skip & raise bounds e=Export q=Quit l=Lean{scroll} "
        if narrow:
            scroll = " ↑/↓/j/k" if log_visible_rows > 0 else ""
            return f" Engine failed. r=Retry e=Export q=Quit l=Lean{scroll} "
        scroll = "  ↑/↓/j/k=Scroll" if log_visible_rows > 0 else ""
        return f" Engine failed. r=Retry same bounds  e=Export  q=Quit  l=Lean{scroll} "
    if run_state == RunState.RUNNING_LEAN:
        return " Running Lean 4 build...  e=Export  q=Quit  l=Lean "

    log_hints = (
        "  /=Search  \\=Filter  v=Level  ↑/↓/j/k=Scroll" if log_visible_rows > 0 else ""
    )
    if paused:
        if narrow:
            compact_scroll = " v=Level ↑/↓/j/k=Scroll" if log_visible_rows > 0 else ""
            return f" [PAUSED] p=Resume e=Export q=Quit l=Lean{compact_scroll} "
        return f" [PAUSED]  p=Resume  e=Export  q=Quit  l=Lean{log_hints} "
    if narrow:
        compact_log = " /=Search \\=Filter v=Level" if log_visible_rows > 0 else ""
        return f" p=Pause e=Export q=Quit l=Lean{compact_log} "
    return f" p=Pause  e=Export  q=Quit  l=Lean{log_hints} "


def _fit_modal_footer_text(
    input_mode: str,
    input_query: str,
    raw_text: str,
    max_text_w: int,
) -> str:
    """Keep the active modal prompt prefix and typed query tail visible within max_text_w."""
    if len(raw_text) <= max_text_w or max_text_w <= 0:
        return raw_text[:max_text_w]
    prefix = " Search: " if input_mode == "search" else " Filter: "
    if len(prefix) + 2 >= max_text_w:
        return raw_text[:max_text_w]
    budget = max_text_w - len(prefix) - 1  # reserve trailing cursor '_'
    if len(input_query) <= budget:
        return f"{prefix}{input_query}_"
    tail_len = max(0, budget - 1)  # reserve leading ellipsis '…'
    tail = input_query[-tail_len:] if tail_len > 0 else ""
    return f"{prefix}…{tail}_"[:max_text_w]


def compute_footer_layout(
    height: int,
    width: int,
    run_state: RunState,
    *,
    timestamp: str,
    paused: bool = False,
    show_lean_overlay: bool = False,
    can_raise_bounds: bool = False,
    log_visible_rows: int = 1,
    max_exp: int = 43,
    input_mode: str = "none",
    input_query: str = "",
    toast_text: str = "",
) -> FooterLayout:
    """Compute non-overlapping footer text and timestamp coordinates."""
    footer_y = max(0, height - 1)
    timestamp_x = max(0, width - len(timestamp) - 1)
    # Leave at least one space cell between the left hints and the clock.
    max_text_w = max(0, timestamp_x - 1)
    raw_text = compute_footer_text(
        run_state,
        width=width,
        paused=paused,
        show_lean_overlay=show_lean_overlay,
        can_raise_bounds=can_raise_bounds,
        log_visible_rows=log_visible_rows,
        max_exp=max_exp,
        input_mode=input_mode,
        input_query=input_query,
        toast_text=toast_text,
    )
    if input_mode in ("search", "filter") and run_state != RunState.SHUTTING_DOWN:
        fitted_text = _fit_modal_footer_text(
            input_mode, input_query, raw_text, max_text_w
        )
    else:
        fitted_text = raw_text[:max_text_w]
    return FooterLayout(
        y=footer_y,
        text=fitted_text,
        text_x=0,
        max_text_w=max_text_w,
        timestamp=timestamp,
        timestamp_x=timestamp_x,
    )
