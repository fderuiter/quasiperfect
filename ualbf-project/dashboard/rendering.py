"""Curses UI rendering, overlays, scroll clamping, and keyboard input handling."""

from __future__ import annotations

import collections
import curses
import itertools
import queue
import sys
import threading
import time
from typing import TYPE_CHECKING, Any, Optional

import cert_util
import time_utils
from dashboard.cli import get_dashboard_telemetry_interval
from dashboard.config import MANIFEST_TARGET_MIN_EXP, _MAX_EXP
from dashboard.lifecycle import PipelineAction, RunState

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

_HEADER_SCOPE_TEXT = (
    f"Target: 10^{MANIFEST_TARGET_MIN_EXP} < N < 10^{_MAX_EXP} "
    "(Prototype — Non-Exhaustive)"
)
HEADER_ART = [
    "╔═══════════════════════════════════════════════════════════════╗",
    "║   █ █  █▀█  █   █▀▄  █▀▀   Quasiperfect Number Search         ║",
    "║   █▄█  █▀█  █▄  █▀▄  █▀    Lean4 + Rust Prototype Engine      ║",
    f"║   {_HEADER_SCOPE_TEXT:<60s}║",
    "╚═══════════════════════════════════════════════════════════════╝",
]


def safe_addstr(win, y, x, text, attr=0):
    """Write text to the curses window, silently clipping at the edge."""
    h, w = win.getmaxyx()
    if y < 0 or y >= h or x >= w:
        return
    max_chars = w - x - 1
    if max_chars <= 0:
        return
    try:
        win.addstr(y, x, text[:max_chars], attr)
    except curses.error:
        pass


class RenderMixin:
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
        def _process_queue(self, max_items: Optional[int] = None) -> int: ...
        def _export_telemetry(self) -> None: ...
        def export_diagnostic_snapshot(self) -> Optional[str]: ...

    def _get_lean_theorems(self) -> list[tuple[str, str]]:
        """Return the theorem list displayed in the Lean proof overlay."""
        return LEAN_THEOREMS

    def _log(self, text: str, level: str = "info") -> None:
        ts = time_utils.get_current_timestamp("%H:%M:%S")
        if getattr(self, "is_headless", False):
            # In headless mode, only print milestones and errors, filter out high-frequency info
            if level in ("phase", "success", "error", "qp"):
                print(f"[{ts}] {text}")
                sys.stdout.flush()
        if isinstance(self.log_lines, collections.deque):
            if self.log_lines.maxlen is not None:
                evicted = len(self.log_lines) >= self.log_lines.maxlen
                self.log_lines.append((ts, text, level))
            else:
                self.log_lines.append((ts, text, level))
                evicted = len(self.log_lines) > MAX_LOG_LINES
                if evicted:
                    self.log_lines.popleft()
            if evicted and not self.auto_follow:
                self.log_scroll_offset = max(0, self.log_scroll_offset - 1)
        else:
            self.log_lines.append((ts, text, level))
            if len(self.log_lines) > MAX_LOG_LINES:
                self.log_lines.pop(0)
                if not self.auto_follow:
                    self.log_scroll_offset = max(0, self.log_scroll_offset - 1)

    # ═══════════════════════════════════════════════════════════════════
    #  Rendering & scrolling layout helpers
    # ═══════════════════════════════════════════════════════════════════

    def _lean_overlay_layout(self, y, h):
        """Return (max_panel_h, visible_rows) for the Lean overlay at row y and height h."""
        available_h = max(0, h - y - 1)
        if h >= 30:
            max_panel_h = max(0, available_h - 14)
        else:
            max_panel_h = available_h
        visible_rows = max(0, max_panel_h - 7)
        return max_panel_h, visible_rows

    def _clamp_lean_scroll(self, visible_rows=None):
        """Clamp lean_scroll_offset to valid bounds for the current viewport."""
        if visible_rows is None:
            if self.stdscr is not None:
                h, _ = self.stdscr.getmaxyx()
                _, visible_rows = self._lean_overlay_layout(len(HEADER_ART) + 1, h)
            else:
                visible_rows = 0
        max_offset = max(0, len(self._get_lean_theorems()) - visible_rows)
        self.lean_scroll_offset = max(0, min(self.lean_scroll_offset, max_offset))
        return self.lean_scroll_offset

    def _log_panel_visible_rows(self) -> int:
        """Return the number of visible rows in the Event Stream panel for the current terminal size."""
        if self.stdscr is None:
            return 0
        h, w = self.stdscr.getmaxyx()
        if h < 24 or w < 70:
            return 0
        y = len(HEADER_ART) + 1
        if self.show_lean_overlay:
            return 0
        y += 1  # compact Lean status line
        panel_w = w - 2
        panel_h = 14
        footer_y = h - 1
        y_bar = y + panel_h
        bar_w = panel_w - 12
        y_bar += 1  # sparkline row
        if y_bar < footer_y and self.throughput_hist and bar_w > 10:
            y_bar += 1
        if y_bar < footer_y and self.bound_history:
            y_bar += 1
            if y_bar < footer_y:
                y_bar += 1
            for _ in self.bound_history[-3:]:
                if y_bar >= footer_y:
                    break
                y_bar += 1
        log_y = y_bar + 1
        log_h = h - log_y - 1
        return max(0, log_h - 2) if log_h >= 3 else 0

    def _clamp_log_scroll(self, visible_rows: Optional[int] = None) -> int:
        """Clamp log_scroll_offset to valid bounds for the Event Stream viewport."""
        if visible_rows is None:
            visible_rows = self._log_panel_visible_rows()
        max_offset = max(0, len(self.log_lines) - visible_rows)
        if self.auto_follow:
            self.log_scroll_offset = max_offset
        else:
            self.log_scroll_offset = max(0, min(self.log_scroll_offset, max_offset))
        return self.log_scroll_offset

    def handle_key(self, key: int) -> None:
        """Process a single keypress in interactive mode."""
        if key in (ord("q"), ord("Q")):
            self.request_shutdown()
        elif key in (ord("p"), ord("P")):
            self.toggle_pause()
        elif key in (ord("r"), ord("R")):
            state = self.run_state
            if state == RunState.COMPLETED:
                if self.can_raise_bounds:
                    self.action_queue.put(PipelineAction.RAISE_AND_RERUN)
                else:
                    self._log(
                        f"■ Cannot raise bounds: upper bound already reached manifest ceiling 10^{_MAX_EXP}.",
                        "phase",
                    )
            elif state in (RunState.FAILED_LEAN, RunState.FAILED_ENGINE):
                self.action_queue.put(PipelineAction.RETRY)
        elif key in (ord("s"), ord("S"), ord("n"), ord("N")):
            if self.run_state in (RunState.FAILED_LEAN, RunState.FAILED_ENGINE):
                if self.can_raise_bounds:
                    self.action_queue.put(PipelineAction.RAISE_AND_RERUN)
                else:
                    self._log(
                        f"■ Cannot raise bounds: upper bound already reached manifest ceiling 10^{_MAX_EXP}.",
                        "phase",
                    )
        elif key in (ord("e"), ord("E")):
            self.export_diagnostic_snapshot()
        elif key in (ord("l"), ord("L")):
            self.show_lean_overlay = not self.show_lean_overlay
            self._clamp_lean_scroll()
        elif key == curses.KEY_RESIZE:
            if self.stdscr is not None:
                self.stdscr.clear()
            self._clamp_lean_scroll()
            self._clamp_log_scroll()
        elif self.show_lean_overlay:
            visible_rows = 0
            if self.stdscr is not None:
                h, _ = self.stdscr.getmaxyx()
                _, visible_rows = self._lean_overlay_layout(len(HEADER_ART) + 1, h)
            page_step = max(1, visible_rows)
            if key in (curses.KEY_UP, ord("k")):
                self.lean_scroll_offset -= 1
                self._clamp_lean_scroll(visible_rows)
            elif key in (curses.KEY_DOWN, ord("j")):
                self.lean_scroll_offset += 1
                self._clamp_lean_scroll(visible_rows)
            elif key == curses.KEY_PPAGE:
                self.lean_scroll_offset -= page_step
                self._clamp_lean_scroll(visible_rows)
            elif key == curses.KEY_NPAGE:
                self.lean_scroll_offset += page_step
                self._clamp_lean_scroll(visible_rows)
        elif key in (
            curses.KEY_UP,
            curses.KEY_DOWN,
            ord("k"),
            ord("j"),
            curses.KEY_PPAGE,
            curses.KEY_NPAGE,
            curses.KEY_END,
        ):
            visible_rows = self._log_panel_visible_rows()
            max_offset = max(0, len(self.log_lines) - visible_rows)
            page_step = max(1, visible_rows)
            if key == curses.KEY_END:
                self.auto_follow = True
                self._clamp_log_scroll(visible_rows)
            elif key in (curses.KEY_UP, ord("k")):
                if self.auto_follow:
                    self.log_scroll_offset = max_offset
                self.log_scroll_offset = max(0, self.log_scroll_offset - 1)
                if self.log_scroll_offset < max_offset:
                    self.auto_follow = False
            elif key == curses.KEY_PPAGE:
                if self.auto_follow:
                    self.log_scroll_offset = max_offset
                self.log_scroll_offset = max(0, self.log_scroll_offset - page_step)
                if self.log_scroll_offset < max_offset:
                    self.auto_follow = False
            elif key in (curses.KEY_DOWN, ord("j")):
                if not self.auto_follow:
                    self.log_scroll_offset = min(max_offset, self.log_scroll_offset + 1)
                    if self.log_scroll_offset >= max_offset:
                        self.auto_follow = True
                else:
                    self.log_scroll_offset = max_offset
            elif key == curses.KEY_NPAGE:
                if not self.auto_follow:
                    self.log_scroll_offset = min(
                        max_offset, self.log_scroll_offset + page_step
                    )
                    if self.log_scroll_offset >= max_offset:
                        self.auto_follow = True
                else:
                    self.log_scroll_offset = max_offset

    def _handle_key(self, c: int) -> None:
        """Backward-compatible alias for handle_key."""
        self.handle_key(c)

    def get_footer_text(self) -> str:
        """Return the state-specific footer text for the current RunState."""
        state = self.run_state
        if state == RunState.SHUTTING_DOWN:
            return " Shutting down... terminating active processes... "
        if self.show_lean_overlay:
            return " q=Quit  l=Close Lean  ↑/↓/j/k/PgUp/PgDn=Scroll "
        if state == RunState.COMPLETED:
            if self.can_raise_bounds:
                return " Search complete. Press 'r' to raise bounds & re-run, 'q' to quit.  e=Export "
            return (
                f" Search complete (10^{_MAX_EXP} ceiling reached).  e=Export  q=Quit "
            )
        if state == RunState.FAILED_LEAN:
            if self.can_raise_bounds:
                return " Lean build failed. r=Retry same bounds  s=Skip & raise bounds  e=Export  q=Quit "
            return " Lean build failed. r=Retry same bounds  e=Export  q=Quit "
        if state == RunState.FAILED_ENGINE:
            if self.can_raise_bounds:
                return " Engine failed. r=Retry same bounds  s=Skip & raise bounds  e=Export  q=Quit "
            return " Engine failed. r=Retry same bounds  e=Export  q=Quit "
        if state == RunState.RUNNING_LEAN:
            return " Running Lean 4 build...  e=Export  q=Quit  l=Lean "
        if self.paused:
            return " [PAUSED]  p=Resume  e=Export  q=Quit  l=Lean  ↑/↓/j/k=Scroll "
        return " p=Pause  e=Export  q=Quit  l=Lean  ↑/↓/j/k=Scroll "

    def _draw_loop(self):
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
                try:
                    self._render()
                except Exception:
                    pass
        except KeyboardInterrupt:
            self.request_shutdown(reason="SIGINT")
        finally:
            self.shutdown()
            self._restore_signal_handlers()

    def _render(self):
        self.stdscr.erase()
        h, w = self.stdscr.getmaxyx()

        if h < 24 or w < 70:
            safe_addstr(
                self.stdscr,
                0,
                0,
                f"Terminal too small ({w}×{h}). Need ≥70×24.",
                self.C_RED,
            )
            self.stdscr.refresh()
            return

        y = 0

        # ── ASCII Header ───────────────────────────────────────────────
        for i, art_line in enumerate(HEADER_ART):
            x = max(0, (w - len(art_line)) // 2)
            safe_addstr(self.stdscr, y + i, x, art_line, self.C_CYAN | curses.A_BOLD)
        y += len(HEADER_ART) + 1

        # ── Lean Overlay ───────────────────────────────────────────────
        if self.show_lean_overlay:
            y = self._render_lean_overlay(y, w, h)
        else:
            # Show compact Lean status in header area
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
                y,
                1,
                f"Lean [{lean_sym}]{sorry_str}  (press 'l' for details)",
                lean_col,
            )
            y += 1

        if self.show_lean_overlay and h < 30:
            self._render_footer(h, w)
            self.stdscr.refresh()
            return

        # ── Main Dashboard Box ─────────────────────────────────────────
        panel_x = 1
        panel_w = w - 2
        panel_h = 14
        dashboard_title = f"Engine Dashboard — Run #{self.current_run}"
        if self.paused:
            dashboard_title += " [PAUSED]"
        self._draw_box(
            y,
            panel_x,
            panel_w,
            panel_h,
            dashboard_title,
            self.C_CYAN,
        )

        row = y + 1
        self._label_value(
            row, panel_x + 2, "Phase      ", self.phase_text, self.C_BOLD, panel_w
        )
        row += 1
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
            row,
            panel_x + 2,
            "Status     ",
            self.status_text[: panel_w - 20],
            status_color,
            panel_w,
        )

        row += 1
        safe_addstr(
            self.stdscr, row, panel_x, "├" + "─" * (panel_w - 2) + "┤", self.C_CYAN
        )

        row += 1
        uptime = time_utils.format_hhmmss(time.time() - self.global_start)
        self._label_value(
            row, panel_x + 2, "Uptime     ", uptime, self.C_WHITE, panel_w
        )
        row += 1
        self._label_value(
            row, panel_x + 2, "Processed  ", self.processed_text, self.C_WHITE, panel_w
        )
        row += 1
        self._label_value(
            row, panel_x + 2, "Throughput ", self.rate_text, self.C_WHITE, panel_w
        )
        row += 1
        self._label_value(
            row, panel_x + 2, "ETA        ", self.eta_text, self.C_YELLOW, panel_w
        )

        col2 = panel_x + max(38, panel_w // 2)
        stat_row = y + 4
        scope_color = self.C_GREEN if self.search_exhaustive else self.C_YELLOW
        self._label_value(
            stat_row,
            col2,
            "Search Scope",
            self.search_scope_status,
            scope_color,
            panel_w,
        )
        stat_row += 1
        self._label_value(
            stat_row,
            col2,
            "Target    ",
            self.target_bound,
            self.C_MAGENTA | curses.A_BOLD,
            panel_w,
        )
        stat_row += 1
        self._label_value(
            stat_row, col2, "Retained  ", self.retained_comps, self.C_WHITE, panel_w
        )
        stat_row += 1
        self._label_value(
            stat_row, col2, "Sieve ✗   ", self.pruned_comps, self.C_YELLOW, panel_w
        )
        stat_row += 1
        qp_color = self.C_GREEN | curses.A_BOLD if self.qp_found > 0 else self.C_WHITE
        self._label_value(
            stat_row, col2, "QP Found  ", str(self.qp_found), qp_color, panel_w
        )

        row += 1
        safe_addstr(
            self.stdscr, row, panel_x, "├" + "─" * (panel_w - 2) + "┤", self.C_CYAN
        )

        row += 1
        prune_strs = [
            f"AbundancePrune: {self.abundance_pruned:,}",
            f"RaycastPrune: {getattr(self, 'raycast_pruned', 0):,}",
            f"BoundaryPrune: {getattr(self, 'boundary_pruned', 0):,}",
        ]
        prune_line = "  │  ".join(prune_strs)
        safe_addstr(
            self.stdscr, row, panel_x + 2, prune_line[: panel_w - 4], self.C_MAGENTA
        )

        row += 1
        active_line = (
            f"Active Primes ({self.active_primes_cnt}): {self.active_primes_str}"
        )
        safe_addstr(
            self.stdscr, row, panel_x + 2, active_line[: panel_w - 4], self.C_CYAN
        )

        row += 1
        lean_sym = "✓" if self.lean_initialized else "…"
        lean_col = self.C_GREEN if self.lean_initialized else self.C_YELLOW
        safe_addstr(self.stdscr, row, panel_x + 2, f"Lean FFI [{lean_sym}]", lean_col)

        row += 1
        scope_line = (
            f"Scope: p < {self.scope_sieve_limit}, e <= {self.scope_max_exponent} "
            f"({'exhaustive' if self.search_exhaustive else 'non-exhaustive — no lower bound established'})"
        )
        safe_addstr(
            self.stdscr,
            row,
            panel_x + 2,
            scope_line[: panel_w - 4],
            self.C_GREEN if self.search_exhaustive else self.C_YELLOW,
        )

        # ── Progress Bar ───────────────────────────────────────────────
        footer_y = h - 1
        y_bar = y + panel_h
        bar_w = panel_w - 12
        if y_bar < footer_y and bar_w > 10:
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
                self.stdscr, y_bar, panel_x + 1, f" [{bar}]{pct_str}", bar_color
            )

        # ── Sparkline ──────────────────────────────────────────────────
        y_bar += 1
        if y_bar < footer_y and self.throughput_hist and bar_w > 10:
            spark_chars = " ▁▂▃▄▅▆▇█"
            hist = self.throughput_hist[-(panel_w - 20) :]
            if hist:
                max_val = max(hist) if max(hist) > 0 else 1
                spark = "".join(
                    spark_chars[int((v / max_val) * (len(spark_chars) - 1))]
                    for v in hist
                )
                safe_addstr(
                    self.stdscr, y_bar, panel_x + 2, "Throughput: ", self.C_LABEL
                )
                safe_addstr(
                    self.stdscr,
                    y_bar,
                    panel_x + 14,
                    spark[: panel_w - 16],
                    self.C_GREEN,
                )
            y_bar += 1

        # ── Bound History (if any previous runs) ──────────────────────
        if y_bar < footer_y and self.bound_history:
            y_bar += 1
            if y_bar < footer_y:
                history_title = (
                    f"─── Bound History (last 3 of {len(self.bound_history)}) ───"
                    if len(self.bound_history) > 3
                    else "─── Bound History ───"
                )
                safe_addstr(
                    self.stdscr,
                    y_bar,
                    panel_x + 2,
                    history_title[: panel_w - 4],
                    self.C_MAGENTA | curses.A_BOLD,
                )
                y_bar += 1
            for bmin, bmax, result, elapsed in self.bound_history[-3:]:
                if y_bar >= footer_y:
                    break
                elapsed_str = time_utils.format_hhmmss(elapsed)
                entry = f"  10^{bmin}..10^{bmax}: {result} ({elapsed_str})"
                color = (
                    self.C_GREEN
                    if "✓" in result
                    else (self.C_YELLOW if "⏹" in result else self.C_RED)
                )
                safe_addstr(
                    self.stdscr, y_bar, panel_x + 2, entry[: panel_w - 4], color
                )
                y_bar += 1

        # ── Log Panel ──────────────────────────────────────────────────
        log_y = y_bar + 1
        log_x = 1
        log_w = w - 2
        log_h = h - log_y - 1
        if log_h >= 3:
            max_visible = max(0, log_h - 2)
            self._clamp_log_scroll(max_visible)
            visible = (
                list(
                    itertools.islice(
                        self.log_lines,
                        self.log_scroll_offset,
                        self.log_scroll_offset + max_visible,
                    )
                )
                if max_visible > 0
                else []
            )
            if self.auto_follow:
                log_title = "Event Stream"
            else:
                total_logs = len(self.log_lines)
                if total_logs > 0 and visible:
                    start_idx = self.log_scroll_offset + 1
                    end_idx = self.log_scroll_offset + len(visible)
                    log_title = f"Event Stream [{start_idx}-{end_idx}/{total_logs}]"
                else:
                    log_title = f"Event Stream [0/{total_logs}]"
            self._draw_box(log_y, log_x, log_w, log_h, log_title, self.C_MAGENTA)

            for i, (ts, text, level) in enumerate(visible):
                color = self.C_WHITE
                if level == "error":
                    color = self.C_RED | curses.A_BOLD
                elif level == "success":
                    color = self.C_GREEN
                elif level == "phase":
                    color = self.C_CYAN | curses.A_BOLD
                elif level == "qp":
                    color = self.C_GREEN | curses.A_BOLD
                entry = f"[{ts}] {text}"
                safe_addstr(
                    self.stdscr, log_y + 1 + i, log_x + 1, entry[: log_w - 3], color
                )

        # ── Footer ─────────────────────────────────────────────────────
        self._render_footer(h, w)
        self.stdscr.refresh()

    def _render_footer(self, h, w):
        """Render the bottom keybinding and timestamp footer bar."""
        footer_y = h - 1
        footer = self.get_footer_text()
        safe_addstr(self.stdscr, footer_y, 0, footer, self.C_HEADER)
        ts_str = time_utils.get_current_timestamp(" %H:%M:%S ")
        safe_addstr(
            self.stdscr, footer_y, max(0, w - len(ts_str) - 1), ts_str, self.C_HEADER
        )

    def _render_lean_overlay(self, y, w, h):
        """Render the Lean proof status overlay panel."""
        panel_x = 1
        panel_w = w - 2
        _, visible_rows = self._lean_overlay_layout(y, h)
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
            f"Lean 4 Proof Status [{range_str}] (press 'l' to close)",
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
            row, panel_x + 2, "lake build", bs, build_sym.get(bs, self.C_WHITE), panel_w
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
            label = f"{thm_name:<35s}"
            safe_addstr(self.stdscr, row, panel_x + 2, label, self.C_LABEL)
            safe_addstr(self.stdscr, row, panel_x + 38, sym, col)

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
                panel_w,
            )
        else:
            self._label_value(
                row,
                panel_x + 2,
                "Verified Logic Hash",
                getattr(self.lean_status, "verified_logic_hash", "—"),
                self.C_CYAN,
                panel_w,
            )

        return y + panel_h

    # ═══════════════════════════════════════════════════════════════════
    #  Drawing helpers
    # ═══════════════════════════════════════════════════════════════════

    def _draw_box(self, y, x, w, h, title, color):
        safe_addstr(self.stdscr, y, x, "╭" + "─" * (w - 2) + "╮", color)
        for i in range(1, h - 1):
            safe_addstr(self.stdscr, y + i, x, "│", color)
            safe_addstr(self.stdscr, y + i, x + w - 1, "│", color)
        safe_addstr(self.stdscr, y + h - 1, x, "╰" + "─" * (w - 2) + "╯", color)
        safe_addstr(self.stdscr, y, x + 2, f" {title} ", color | curses.A_BOLD)

    def _label_value(self, y, x, label, value, value_color, panel_w):
        safe_addstr(self.stdscr, y, x, f"{label}: ", self.C_LABEL)
        safe_addstr(
            self.stdscr,
            y,
            x + len(label) + 2,
            str(value)[: panel_w - len(label) - 6],
            value_color,
        )
