"""Curses UI rendering, overlays, scroll clamping, and keyboard input handling."""

from __future__ import annotations

import collections
import contextlib
import curses
import queue
import sys
import threading
import time
from typing import TYPE_CHECKING, Any

import cert_util
import time_utils
from dashboard.cli import get_dashboard_telemetry_interval
from dashboard.config import _MAX_EXP, MANIFEST_TARGET_MIN_EXP
from dashboard.input_handler import InputMixin
from dashboard.layout import (
    DashboardLayout,
    LeanOverlayLayout,
    compute_dashboard_layout,
    compute_footer_layout,
    compute_footer_text,
    compute_lean_overlay_bounds,
)
from dashboard.lifecycle import PipelineAction, RunState
from dashboard.log_filter import (
    find_match_spans,
    find_search_matches,
    format_log_entry,
    matches_log_entry,
)
from dashboard.scope_format import (
    format_done_scope_status,
    format_panel_scope_line,
    format_scope_summary,
)

REFRESH_HZ = (
    1000 / get_dashboard_telemetry_interval()
)  # UI refresh rate (frames per second)
MAX_LOG_LINES = 300  # scrollback buffer for the live event stream
MAX_QUEUE_ITEMS_PER_TICK = 256  # per-tick cap for interactive UI queue draining

LEAN_THEOREMS: list[tuple[str, str]] = []
for _thm in cert_util.CORE_THEOREMS:
    _parts = _thm.split(".")
    _name = _parts[-1]
    _module = "/".join(_parts[1:-1]) + ".lean"
    LEAN_THEOREMS.append((_name, _module))

_HEADER_INNER_WIDTH = 60


def _format_compact_count(value: int) -> str:
    """Format an integer compactly with K/M/B/T suffixes when exact counts overflow."""
    abs_val = abs(value)
    sign = "-" if value < 0 else ""
    for suffix, threshold in (
        ("T", 1_000_000_000_000),
        ("B", 1_000_000_000),
        ("M", 1_000_000),
        ("K", 1_000),
    ):
        if abs_val >= threshold:
            scaled = abs_val / threshold
            formatted = f"{scaled:.1f}" if scaled < 100 else f"{scaled:.0f}"
            if formatted.endswith(".0"):
                formatted = formatted[:-2]
            return f"{sign}{formatted}{suffix}"
    return f"{value:,}"


def format_pruning_strip(
    abundance_pruned: int,
    raycast_pruned: int,
    boundary_pruned: int,
    max_width: int,
) -> str:
    """Format the 3-counter pruning strip to fit max_width without mid-number slicing."""
    if max_width <= 0:
        return ""
    full = (
        f"AbundancePrune: {abundance_pruned:,}  │  "
        f"RaycastPrune: {raycast_pruned:,}  │  "
        f"BoundaryPrune: {boundary_pruned:,}"
    )
    if len(full) <= max_width:
        return full
    compact_exact = (
        f"Abund: {abundance_pruned:,} │ "
        f"Ray: {raycast_pruned:,} │ "
        f"Bound: {boundary_pruned:,}"
    )
    if len(compact_exact) <= max_width:
        return compact_exact
    ab_short = _format_compact_count(abundance_pruned)
    ray_short = _format_compact_count(raycast_pruned)
    bound_short = _format_compact_count(boundary_pruned)
    compact_abbrev = f"Abund: {ab_short} │ Ray: {ray_short} │ Bound: {bound_short}"
    if len(compact_abbrev) <= max_width:
        return compact_abbrev
    tight = f"Abund:{ab_short}│Ray:{ray_short}│Bound:{bound_short}"
    return tight[:max_width]


def build_header_art(target_bound: str, exhaustive: bool) -> list[str]:
    """Build the 65-character-wide header banner for the live target interval and scope."""
    status_label = "(Exhaustive)" if exhaustive else "(Prototype — Non-Exhaustive)"
    engine_subtitle = (
        "Lean4 + Rust Verification Engine"
        if exhaustive
        else "Lean4 + Rust Prototype Engine"
    )
    scope_text = f"Target: {target_bound} {status_label}"
    if len(scope_text) > _HEADER_INNER_WIDTH:
        scope_text = scope_text[: _HEADER_INNER_WIDTH - 1] + "…"
    return [
        "╔═══════════════════════════════════════════════════════════════╗",
        "║   █ █  █▀█  █   █▀▄  █▀▀   Quasiperfect Number Search         ║",
        f"║   █▄█  █▀█  █▄  █▀▄  █▀    {engine_subtitle:<35s}║",
        f"║   {scope_text:<60s}║",
        "╚═══════════════════════════════════════════════════════════════╝",
    ]


def build_compact_header(target_bound: str, exhaustive: bool) -> str:
    """Build the single-line compact header for short terminals."""
    status_label = "Exhaustive" if exhaustive else "Non-Exhaustive"
    return f"UALBF — Quasiperfect Search | {target_bound} ({status_label})"


_DEFAULT_TARGET_BOUND = f"10^{MANIFEST_TARGET_MIN_EXP} < N < 10^{_MAX_EXP}"
HEADER_ART = build_header_art(_DEFAULT_TARGET_BOUND, exhaustive=False)
COMPACT_HEADER_TEXT = build_compact_header(_DEFAULT_TARGET_BOUND, exhaustive=False)


def safe_addstr(win: Any, y: int, x: int, text: str, attr: int = 0) -> None:
    """Write text to the curses window, silently clipping at the edge."""
    h, w = win.getmaxyx()
    if y < 0 or y >= h or x >= w:
        return
    max_chars = w - x - 1
    if max_chars <= 0:
        return
    with contextlib.suppress(curses.error):
        win.addstr(y, x, text[:max_chars], attr)


class RenderMixin(InputMixin):
    """Mixin providing curses rendering, Lean overlay, log scrollback, and key handling."""

    stdscr: Any
    stop_event: threading.Event
    action_queue: queue.Queue[PipelineAction]
    run_state: RunState
    paused: bool
    show_lean_overlay: bool
    lean_scroll_offset: int
    log_lines: collections.deque[tuple[str, str, str]] | list[tuple[str, str, str]]
    log_scroll_offset: int
    auto_follow: bool
    toast_text: str
    toast_expires_at: float
    throughput_hist: list[float]
    bound_history: list[tuple[int, int, str, float]]
    lean_status: Any
    current_run: int
    phase_text: str
    status_text: str
    global_start: float
    processed_text: str
    rate_text: str
    eta_text: str
    search_exhaustive: bool
    search_scope_status: str
    target_bound: str
    retained_comps: str
    pruned_comps: str
    qp_found: int
    abundance_pruned: int
    raycast_pruned: int
    boundary_pruned: int
    active_primes_cnt: int
    active_primes_str: str
    lean_initialized: bool
    scope_sieve_limit: int
    scope_effective_sieve_limit: int | None
    scope_max_exponent: int
    is_indeterminate: bool
    progress_pct: float
    C_CYAN: int
    C_GREEN: int
    C_YELLOW: int
    C_RED: int
    C_MAGENTA: int
    C_WHITE: int
    C_BOLD: int
    C_LABEL: int
    C_HEADER: int
    C_BLUE: int

    if TYPE_CHECKING:

        @property
        def can_raise_bounds(self) -> bool: ...
        def request_shutdown(self, reason: str = "") -> None: ...
        def toggle_pause(self) -> bool: ...
        def _install_signal_handlers(self) -> None: ...
        def _restore_signal_handlers(self) -> None: ...
        def shutdown(self, grace_seconds: float = ...) -> None: ...
        def _process_queue(self, max_items: int | None = None) -> int: ...
        def _export_telemetry(self) -> None: ...
        def export_diagnostic_snapshot(self) -> str | None: ...

    def _get_lean_theorems(self) -> list[tuple[str, str]]:
        """Return the theorem list displayed in the Lean proof overlay."""
        return LEAN_THEOREMS

    def _log(self, text: str, level: str = "info") -> None:
        ts = time_utils.get_current_timestamp("%H:%M:%S")
        entry = (ts, text, level)
        if getattr(self, "is_headless", False):
            filter_query = getattr(self, "filter_query", "")
            level_preset = getattr(self, "level_filter", "all")
            if filter_query:
                if matches_log_entry(
                    entry, filter_query=filter_query, level_preset=level_preset
                ):
                    print(f"[{ts}] {text}")
                    sys.stdout.flush()
            elif level in ("phase", "success", "error", "qp"):
                # In headless mode, only print milestones and errors, filter out high-frequency info
                print(f"[{ts}] {text}")
                sys.stdout.flush()
        if isinstance(self.log_lines, collections.deque):
            if self.log_lines.maxlen is not None:
                evicted = len(self.log_lines) >= self.log_lines.maxlen
                self.log_lines.append(entry)
            else:
                self.log_lines.append(entry)
                evicted = len(self.log_lines) > MAX_LOG_LINES
                if evicted:
                    self.log_lines.popleft()
            if evicted and not self.auto_follow:
                self.log_scroll_offset = max(0, self.log_scroll_offset - 1)
        else:
            self.log_lines.append(entry)
            if len(self.log_lines) > MAX_LOG_LINES:
                self.log_lines.pop(0)
                if not self.auto_follow:
                    self.log_scroll_offset = max(0, self.log_scroll_offset - 1)

    # ═══════════════════════════════════════════════════════════════════
    #  Rendering & scrolling layout helpers
    # ═══════════════════════════════════════════════════════════════════

    def _compute_layout(
        self,
        height: int | None = None,
        width: int | None = None,
        *,
        show_lean_overlay: bool | None = None,
    ) -> DashboardLayout:
        """Compute the active DashboardLayout for the current terminal and UI flags."""
        if height is None or width is None:
            if self.stdscr is None:
                return compute_dashboard_layout(0, 0)
            h, w = self.stdscr.getmaxyx()
        else:
            h, w = height, width
        overlay = (
            self.show_lean_overlay if show_lean_overlay is None else show_lean_overlay
        )
        return compute_dashboard_layout(
            h,
            w,
            show_lean_overlay=overlay,
            total_lean_theorems=len(self._get_lean_theorems()),
            has_throughput_hist=bool(self.throughput_hist),
            bound_history_count=len(self.bound_history),
            full_header_lines=len(HEADER_ART),
        )

    def _lean_overlay_layout(self, y: int, h: int) -> tuple[int, int]:
        """Return (max_panel_h, visible_rows) for the Lean overlay at row y and height h."""
        return compute_lean_overlay_bounds(y, h)

    def _log_panel_visible_rows(self) -> int:
        """Return the number of visible rows in the Event Stream panel for the current terminal size."""
        if self.stdscr is None:
            return 0
        return self._compute_layout().log_visible_rows

    def _active_toast_text(self) -> str:
        """Return active footer toast text if unexpired, clearing expired state."""
        toast = getattr(self, "toast_text", "")
        if not toast:
            return ""
        expires_at = getattr(self, "toast_expires_at", 0.0)
        if time.monotonic() >= expires_at:
            self.toast_text = ""
            self.toast_expires_at = 0.0
            return ""
        return toast

    def get_footer_text(
        self,
        width: int | None = None,
        log_visible_rows: int | None = None,
    ) -> str:
        """Return the state-specific footer text for the current RunState."""
        if width is None:
            if self.stdscr is not None:
                _, width = self.stdscr.getmaxyx()
            else:
                width = 100
        if log_visible_rows is None:
            if self.stdscr is not None:
                log_visible_rows = self._log_panel_visible_rows()
            else:
                log_visible_rows = 1
        input_mode = getattr(self, "input_mode", "none")
        input_query = (
            getattr(self, "search_query", "")
            if input_mode == "search"
            else (getattr(self, "filter_query", "") if input_mode == "filter" else "")
        )
        return compute_footer_text(
            self.run_state,
            width=width,
            paused=self.paused,
            show_lean_overlay=self.show_lean_overlay,
            can_raise_bounds=self.can_raise_bounds,
            log_visible_rows=log_visible_rows,
            max_exp=_MAX_EXP,
            input_mode=input_mode,
            input_query=input_query,
            toast_text=self._active_toast_text(),
        )

    def _draw_loop(self) -> None:
        self._install_signal_handlers()
        try:
            if getattr(self, "is_headless", False):
                while not self.stop_event.is_set():
                    self._process_queue()
                    self._export_telemetry()
                    self.stop_event.wait(1.0 / REFRESH_HZ)
                self._process_queue()
                self._export_telemetry()
                return

            normal_timeout_ms = int(1000 / REFRESH_HZ)
            fast_drain_active = False
            while not self.stop_event.is_set():
                processed = self._process_queue(max_items=MAX_QUEUE_ITEMS_PER_TICK)
                has_backlog = (
                    processed >= MAX_QUEUE_ITEMS_PER_TICK
                    and hasattr(self, "queue")
                    and not self.queue.empty()
                )
                if hasattr(self.stdscr, "timeout"):
                    if has_backlog and not fast_drain_active:
                        self.stdscr.timeout(0)
                        fast_drain_active = True
                    elif not has_backlog and fast_drain_active:
                        self.stdscr.timeout(normal_timeout_ms)
                        fast_drain_active = False
                self._render()
                try:
                    c = self.stdscr.getch()
                    if c != -1:
                        self.handle_key(c)
                except curses.error:
                    pass
                except KeyboardInterrupt:
                    self.request_shutdown(reason="SIGINT")

            if self.stdscr is not None:
                with contextlib.suppress(Exception):
                    self._render()
        except KeyboardInterrupt:
            self.request_shutdown(reason="SIGINT")
        finally:
            self.shutdown()
            self._restore_signal_handlers()

    def _render(self) -> None:
        self.stdscr.erase()
        h, w = self.stdscr.getmaxyx()
        layout = self._compute_layout(h, w)

        if layout.too_small:
            safe_addstr(
                self.stdscr,
                0,
                0,
                f"Terminal too small ({w}×{h}). Need ≥70×24.",
                self.C_RED,
            )
            self.stdscr.refresh()
            return

        # ── Header ─────────────────────────────────────────────────────
        if layout.compact_header:
            banner = build_compact_header(self.target_bound, self.search_exhaustive)[
                : max(0, w - 2)
            ]
            x = max(0, (w - len(banner)) // 2)
            safe_addstr(
                self.stdscr, layout.header_y, x, banner, self.C_CYAN | curses.A_BOLD
            )
        else:
            header_lines = build_header_art(self.target_bound, self.search_exhaustive)
            for i, art_line in enumerate(header_lines):
                x = max(0, (w - len(art_line)) // 2)
                safe_addstr(
                    self.stdscr,
                    layout.header_y + i,
                    x,
                    art_line,
                    self.C_CYAN | curses.A_BOLD,
                )

        # ── Lean Overlay or Compact Status Line ────────────────────────
        if layout.lean_overlay is not None:
            self._render_lean_overlay(
                layout.lean_overlay.y, w, h, overlay_layout=layout.lean_overlay
            )
        elif layout.lean_status_y is not None:
            scan_failed = getattr(self.lean_status, "scan_ok", None) is False
            lean_sym = (
                "✗"
                if (self.lean_status.build_ok is False or scan_failed)
                else ("✓" if self.lean_status.build_ok else "…")
            )
            lean_col = (
                self.C_RED
                if (self.lean_status.build_ok is False or scan_failed)
                else (self.C_GREEN if self.lean_status.build_ok else self.C_YELLOW)
            )
            if scan_failed:
                scan_err = (
                    getattr(self.lean_status, "scan_error", None)
                    or "manifest load failed"
                )
                sorry_str = f"  manifest error: {scan_err}"
            elif self.lean_status.theorems:
                sorry_str = (
                    f"  sorry:{self.lean_status.sorry_count} "
                    f"axiom:{self.lean_status.axiom_count}"
                )
            else:
                sorry_str = ""
            safe_addstr(
                self.stdscr,
                layout.lean_status_y,
                1,
                f"Lean [{lean_sym}]{sorry_str}  (press 'l' for details)",
                lean_col,
            )

        if layout.main_panel is None:
            self._render_footer(h, w, layout=layout)
            self.stdscr.refresh()
            return

        # ── Main Dashboard Box ─────────────────────────────────────────
        main = layout.main_panel
        dashboard_title = f"Engine Dashboard — Run #{self.current_run}"
        if self.paused:
            dashboard_title += " [PAUSED]"
        self._draw_box(
            main.y,
            main.x,
            main.w,
            main.h,
            dashboard_title,
            self.C_CYAN,
        )

        self._label_value(
            main.phase_y,
            main.left_col_x,
            "Phase      ",
            self.phase_text,
            self.C_BOLD,
            main.full_row_max_x,
        )
        status_color = (
            self.C_RED | curses.A_BOLD
            if (
                "CRASH" in self.status_text
                or "ERROR" in self.status_text
                or "FAIL" in self.status_text
            )
            else self.C_YELLOW | curses.A_BOLD
        )
        self._label_value(
            main.status_y,
            main.left_col_x,
            "Status     ",
            self.status_text,
            status_color,
            main.full_row_max_x,
        )

        safe_addstr(
            self.stdscr,
            main.divider1_y,
            main.x,
            "├" + "─" * (main.w - 2) + "┤",
            self.C_CYAN,
        )

        uptime = time_utils.format_hhmmss(time.time() - self.global_start)
        self._label_value(
            main.uptime_y,
            main.left_col_x,
            "Uptime     ",
            uptime,
            self.C_WHITE,
            main.left_col_max_x,
        )
        self._label_value(
            main.processed_y,
            main.left_col_x,
            "Processed  ",
            self.processed_text,
            self.C_WHITE,
            main.left_col_max_x,
        )
        self._label_value(
            main.throughput_y,
            main.left_col_x,
            "Throughput ",
            self.rate_text,
            self.C_WHITE,
            main.left_col_max_x,
        )
        self._label_value(
            main.eta_y,
            main.left_col_x,
            "ETA        ",
            self.eta_text,
            self.C_YELLOW,
            main.left_col_max_x,
        )

        scope_color = self.C_GREEN if self.search_exhaustive else self.C_YELLOW
        scope_label = "Search Scope"
        scope_val_avail = max(
            0, main.right_col_max_x - (main.right_col_x + len(f"{scope_label}: "))
        )
        scope_display = self.search_scope_status
        if len(scope_display) > scope_val_avail:
            if (
                getattr(self, "engine_done", False)
                or self.run_state == RunState.COMPLETED
            ):
                scope_display = format_done_scope_status(
                    getattr(self, "target_bound_min", getattr(self, "bound_min", "")),
                    getattr(self, "target_bound_max", getattr(self, "bound_max", "")),
                    self.search_exhaustive,
                    max_width=scope_val_avail,
                )
            else:
                scope_display = format_scope_summary(
                    self.scope_sieve_limit,
                    self.scope_max_exponent,
                    self.search_exhaustive,
                    getattr(self, "scope_effective_sieve_limit", None),
                    max_width=scope_val_avail,
                )
        self._label_value(
            main.scope_y,
            main.right_col_x,
            scope_label,
            scope_display,
            scope_color,
            main.right_col_max_x,
        )
        self._label_value(
            main.target_y,
            main.right_col_x,
            "Target    ",
            self.target_bound,
            self.C_MAGENTA | curses.A_BOLD,
            main.right_col_max_x,
        )
        self._label_value(
            main.retained_y,
            main.right_col_x,
            "Retained  ",
            self.retained_comps,
            self.C_WHITE,
            main.right_col_max_x,
        )
        self._label_value(
            main.sieve_y,
            main.right_col_x,
            "Sieve ✗   ",
            self.pruned_comps,
            self.C_YELLOW,
            main.right_col_max_x,
        )
        qp_color = self.C_GREEN | curses.A_BOLD if self.qp_found > 0 else self.C_WHITE
        self._label_value(
            main.qp_found_y,
            main.right_col_x,
            "QP Found  ",
            str(self.qp_found),
            qp_color,
            main.right_col_max_x,
        )

        safe_addstr(
            self.stdscr,
            main.divider2_y,
            main.x,
            "├" + "─" * (main.w - 2) + "┤",
            self.C_CYAN,
        )

        prune_line = format_pruning_strip(
            self.abundance_pruned,
            getattr(self, "raycast_pruned", 0),
            getattr(self, "boundary_pruned", 0),
            main.w - 4,
        )
        safe_addstr(
            self.stdscr,
            main.abundance_y,
            main.left_col_x,
            prune_line,
            self.C_MAGENTA,
        )

        active_line = (
            f"Active Primes ({self.active_primes_cnt}): {self.active_primes_str}"
        )
        safe_addstr(
            self.stdscr,
            main.active_primes_y,
            main.left_col_x,
            active_line[: main.w - 4],
            self.C_CYAN,
        )

        lean_sym = "✓" if self.lean_initialized else "…"
        lean_col = self.C_GREEN if self.lean_initialized else self.C_YELLOW
        safe_addstr(
            self.stdscr,
            main.lean_ffi_y,
            main.left_col_x,
            f"Lean FFI [{lean_sym}]"[: main.w - 4],
            lean_col,
        )

        scope_line = format_panel_scope_line(
            self.scope_sieve_limit,
            self.scope_max_exponent,
            self.search_exhaustive,
            getattr(self, "scope_effective_sieve_limit", None),
            max_width=main.w - 4,
        )
        safe_addstr(
            self.stdscr,
            main.scope_notice_y,
            main.left_col_x,
            scope_line[: main.w - 4],
            self.C_GREEN if self.search_exhaustive else self.C_YELLOW,
        )

        # ── Progress Bar ───────────────────────────────────────────────
        bar_w = layout.bar_w
        if layout.progress_y is not None and bar_w > 10:
            if self.is_indeterminate:
                pos = int((self.progress_pct / 100.0) * max(1, bar_w - 6))
                bar = "─" * pos + "▓▓▓▓" + "─" * max(0, bar_w - 4 - pos)
                bar_color = self.C_YELLOW
                pct_str = " ···  "
            else:
                filled = int((self.progress_pct / 100.0) * bar_w)
                bar = "█" * filled + "░" * (bar_w - filled)
                bar_color = self.C_GREEN
                pct_str = f" {self.progress_pct:5.1f}%"
            safe_addstr(
                self.stdscr,
                layout.progress_y,
                main.x + 1,
                f" [{bar}]{pct_str}",
                bar_color,
            )

        # ── Sparkline ──────────────────────────────────────────────────
        if layout.sparkline_y is not None and self.throughput_hist and bar_w > 10:
            spark_chars = " ▁▂▃▄▅▆▇█"
            hist = self.throughput_hist[-(main.w - 20) :]
            if hist:
                max_val = max(hist) if max(hist) > 0 else 1
                spark = "".join(
                    spark_chars[int((v / max_val) * (len(spark_chars) - 1))]
                    for v in hist
                )
                safe_addstr(
                    self.stdscr,
                    layout.sparkline_y,
                    main.left_col_x,
                    "Throughput: ",
                    self.C_LABEL,
                )
                safe_addstr(
                    self.stdscr,
                    layout.sparkline_y,
                    main.x + 14,
                    spark[: main.w - 16],
                    self.C_GREEN,
                )

        # ── Bound History (if any previous runs) ──────────────────────
        if layout.bound_history_header_y is not None and self.bound_history:
            history_title = (
                f"─── Bound History (last {layout.bound_history_rows} of {len(self.bound_history)}) ───"
                if len(self.bound_history) > layout.bound_history_rows
                else "─── Bound History ───"
            )
            safe_addstr(
                self.stdscr,
                layout.bound_history_header_y,
                main.left_col_x,
                history_title[: main.w - 4],
                self.C_MAGENTA | curses.A_BOLD,
            )
            entries = self.bound_history[-layout.bound_history_rows :]
            for idx, (bmin, bmax, result, elapsed) in enumerate(entries):
                elapsed_str = time_utils.format_hhmmss(elapsed)
                entry = f"  10^{bmin}..10^{bmax}: {result} ({elapsed_str})"
                color = (
                    self.C_GREEN
                    if "✓" in result
                    else (self.C_YELLOW if "⏹" in result else self.C_RED)
                )
                safe_addstr(
                    self.stdscr,
                    layout.bound_history_header_y + 1 + idx,
                    main.left_col_x,
                    entry[: main.w - 4],
                    color,
                )

        # ── Log Panel ──────────────────────────────────────────────────
        if layout.log_panel is not None:
            log = layout.log_panel
            max_visible = log.visible_rows
            filtered_logs = self._get_filtered_log_lines()
            total_logs = len(filtered_logs)
            self._clamp_log_scroll(max_visible, filtered_count=total_logs)
            visible = (
                filtered_logs[
                    self.log_scroll_offset : self.log_scroll_offset + max_visible
                ]
                if max_visible > 0
                else []
            )
            filter_query = getattr(self, "filter_query", "")
            level_filter = getattr(self, "level_filter", "all")
            search_query = getattr(self, "search_query", "")
            search_match_index = getattr(self, "search_match_index", None)
            match_indices = (
                find_search_matches(filtered_logs, search_query) if search_query else []
            )

            title_parts = ["Event Stream"]
            if not self.auto_follow:
                if total_logs > 0 and visible:
                    start_idx = self.log_scroll_offset + 1
                    end_idx = self.log_scroll_offset + len(visible)
                    title_parts.append(f"[{start_idx}-{end_idx}/{total_logs}]")
                else:
                    title_parts.append(f"[0/{total_logs}]")
            if level_filter != "all":
                title_parts.append(f"[lvl:{level_filter}]")
            if filter_query:
                title_parts.append(
                    f"[filter:{filter_query} ({total_logs}/{len(self.log_lines)})]"
                )
            if search_query:
                if match_indices:
                    if search_match_index in match_indices:
                        match_pos = match_indices.index(search_match_index) + 1
                        title_parts.append(f"[match {match_pos}/{len(match_indices)}]")
                    else:
                        title_parts.append(f"[{len(match_indices)} matches]")
                else:
                    title_parts.append("[0 matches]")
            log_title = " ".join(title_parts)
            self._draw_box(log.y, log.x, log.w, log.h, log_title, self.C_MAGENTA)

            max_line_w = max(0, log.w - 3)
            for i, entry_tuple in enumerate(visible):
                _, _, level = entry_tuple
                color = self.C_WHITE
                if level == "error":
                    color = self.C_RED | curses.A_BOLD
                elif level == "success":
                    color = self.C_GREEN
                elif level == "phase":
                    color = self.C_CYAN | curses.A_BOLD
                elif level == "qp":
                    color = self.C_GREEN | curses.A_BOLD
                display_entry = format_log_entry(entry_tuple)[:max_line_w]
                row_y = log.y + 1 + i
                row_x = log.x + 1
                view_idx = self.log_scroll_offset + i
                spans = (
                    find_match_spans(display_entry, search_query)
                    if search_query
                    else []
                )
                if not spans:
                    safe_addstr(self.stdscr, row_y, row_x, display_entry, color)
                else:
                    highlight_attr = color | curses.A_REVERSE
                    if view_idx == search_match_index:
                        highlight_attr |= curses.A_BOLD
                    cursor = 0
                    for start, end in spans:
                        if start > cursor:
                            safe_addstr(
                                self.stdscr,
                                row_y,
                                row_x + cursor,
                                display_entry[cursor:start],
                                color,
                            )
                        safe_addstr(
                            self.stdscr,
                            row_y,
                            row_x + start,
                            display_entry[start:end],
                            highlight_attr,
                        )
                        cursor = end
                    if cursor < len(display_entry):
                        safe_addstr(
                            self.stdscr,
                            row_y,
                            row_x + cursor,
                            display_entry[cursor:],
                            color,
                        )

        # ── Footer ─────────────────────────────────────────────────────
        self._render_footer(h, w, layout=layout)
        self.stdscr.refresh()

    def _render_footer(
        self, h: int, w: int, layout: DashboardLayout | None = None
    ) -> None:
        """Render the bottom keybinding and timestamp footer bar."""
        if layout is None:
            layout = self._compute_layout(h, w)
        ts_str = time_utils.get_current_timestamp(" %H:%M:%S ")
        input_mode = getattr(self, "input_mode", "none")
        input_query = (
            getattr(self, "search_query", "")
            if input_mode == "search"
            else (getattr(self, "filter_query", "") if input_mode == "filter" else "")
        )
        footer_layout = compute_footer_layout(
            h,
            w,
            self.run_state,
            timestamp=ts_str,
            paused=self.paused,
            show_lean_overlay=self.show_lean_overlay,
            can_raise_bounds=self.can_raise_bounds,
            log_visible_rows=layout.log_visible_rows,
            max_exp=_MAX_EXP,
            input_mode=input_mode,
            input_query=input_query,
            toast_text=self._active_toast_text(),
        )
        safe_addstr(
            self.stdscr,
            footer_layout.y,
            footer_layout.text_x,
            footer_layout.text,
            self.C_HEADER,
        )
        safe_addstr(
            self.stdscr,
            footer_layout.y,
            footer_layout.timestamp_x,
            footer_layout.timestamp,
            self.C_HEADER,
        )

    def _render_lean_overlay(
        self,
        y: int,
        w: int,
        h: int,
        overlay_layout: LeanOverlayLayout | None = None,
    ) -> int:
        """Render the Lean proof status overlay panel."""
        if overlay_layout is not None:
            panel_x = overlay_layout.x
            panel_w = overlay_layout.w
            visible_rows = overlay_layout.visible_rows
        else:
            panel_x = 1
            panel_w = w - 2
            _, visible_rows = self._lean_overlay_layout(y, h)
        panel_right_x = panel_x + panel_w - 1
        self._clamp_lean_scroll(visible_rows)

        lean_theorems = self._get_lean_theorems()
        total_theorems = len(lean_theorems)
        visible_theorems = lean_theorems[
            self.lean_scroll_offset : self.lean_scroll_offset + visible_rows
        ]
        panel_h = len(visible_theorems) + 7

        if total_theorems > 0 and visible_theorems:
            start_idx = self.lean_scroll_offset + 1
            end_idx = self.lean_scroll_offset + len(visible_theorems)
            range_str = f"{start_idx}-{end_idx}/{total_theorems}"
        else:
            range_str = f"0/{total_theorems}"

        self._draw_box(
            y,
            panel_x,
            panel_w,
            panel_h,
            f"Lean 4 Proof Status [{range_str}] (l/Esc to close)",
            self.C_MAGENTA,
        )

        row = y + 1
        build_sym = {"✓": self.C_GREEN, "✗": self.C_RED, "…": self.C_YELLOW}
        bs = (
            "✓"
            if self.lean_status.build_ok
            else ("✗" if self.lean_status.build_ok is False else "…")
        )
        self._label_value(
            row,
            panel_x + 2,
            "lake build",
            bs,
            build_sym.get(bs, self.C_WHITE),
            panel_right_x,
        )
        row += 1
        safe_addstr(
            self.stdscr, row, panel_x, "├" + "─" * (panel_w - 2) + "┤", self.C_MAGENTA
        )
        row += 1

        for thm_name, filename in visible_theorems:
            status = self.lean_status.theorems.get(thm_name, "—")
            if status == "proven":
                sym, col = "✓ proven", self.C_GREEN
            elif status == "verified":
                sym, col = "✓ verified", self.C_GREEN
            elif status == "conjectural":
                sym, col = "◇ conjectural", self.C_CYAN
            elif status == "sorry":
                sym, col = "⚠ sorry", self.C_YELLOW | curses.A_BOLD
            elif status == "axiomatic":
                sym, col = "✓ axiom", self.C_BLUE
            elif status == "axiom":
                sym, col = "△ axiom", self.C_CYAN
            elif status == "missing":
                sym, col = "✗ missing", self.C_RED
            elif getattr(self.lean_status, "scan_ok", None) is False:
                sym, col = "✗ load error", self.C_RED
            else:
                sym, col = "— unknown", self.C_WHITE
            label = f"{thm_name[:35]:<35s}"
            safe_addstr(self.stdscr, row, panel_x + 2, label, self.C_LABEL)
            safe_addstr(
                self.stdscr,
                row,
                panel_x + 38,
                sym[: max(0, panel_right_x - (panel_x + 38))],
                col,
            )

            # Display truncated hash instead of filename if available
            thm_hash = getattr(self.lean_status, "hashes", {}).get(thm_name, "")
            max_meta_w = max(0, panel_w - 54)
            if max_meta_w > 0:
                meta_text = f"[{thm_hash[:8]}] {filename}" if thm_hash else filename
                safe_addstr(
                    self.stdscr,
                    row,
                    panel_x + 52,
                    meta_text[:max_meta_w],
                    self.C_WHITE,
                )
            row += 1

        row += 1
        safe_addstr(
            self.stdscr, row, panel_x, "├" + "─" * (panel_w - 2) + "┤", self.C_MAGENTA
        )
        row += 1
        if getattr(self.lean_status, "scan_ok", None) is False:
            self._label_value(
                row,
                panel_x + 2,
                "Manifest Error",
                getattr(self.lean_status, "scan_error", None)
                or "Failed to load proof_manifest.json",
                self.C_RED | curses.A_BOLD,
                panel_right_x,
            )
        else:
            self._label_value(
                row,
                panel_x + 2,
                "Verified Logic Hash",
                getattr(self.lean_status, "verified_logic_hash", "—"),
                self.C_CYAN,
                panel_right_x,
            )

        return y + panel_h

    # ═══════════════════════════════════════════════════════════════════
    #  Drawing helpers
    # ═══════════════════════════════════════════════════════════════════

    def _draw_box(self, y: int, x: int, w: int, h: int, title: str, color: int) -> None:
        safe_addstr(self.stdscr, y, x, "╭" + "─" * (w - 2) + "╮", color)
        for i in range(1, h - 1):
            safe_addstr(self.stdscr, y + i, x, "│", color)
            safe_addstr(self.stdscr, y + i, x + w - 1, "│", color)
        safe_addstr(self.stdscr, y + h - 1, x, "╰" + "─" * (w - 2) + "╯", color)
        max_title_w = max(0, w - 4)
        if max_title_w > 0:
            safe_addstr(
                self.stdscr,
                y,
                x + 2,
                f" {title} "[:max_title_w],
                color | curses.A_BOLD,
            )

    def _label_value(
        self, y: int, x: int, label: str, value: object, value_color: int, max_x: int
    ) -> None:
        """Render a 'label: value' pair strictly clipped before column max_x."""
        if max_x <= x:
            return
        prefix = f"{label}: "
        safe_addstr(self.stdscr, y, x, prefix[: max_x - x], self.C_LABEL)
        val_x = x + len(prefix)
        avail = max_x - val_x
        if avail > 0:
            safe_addstr(self.stdscr, y, val_x, str(value)[:avail], value_color)
