"""Interactive keyboard input and viewport scroll-clamping mixin for the dashboard."""

from __future__ import annotations

import collections
import curses
import queue
from typing import TYPE_CHECKING, Any, Optional

from dashboard.config import _MAX_EXP
from dashboard.layout import DashboardLayout
from dashboard.lifecycle import PipelineAction, RunState


class InputMixin:
    """Mixin providing interactive key dispatch and Lean/log scroll clamping."""

    stdscr: Any
    action_queue: queue.Queue[PipelineAction]
    run_state: RunState
    show_lean_overlay: bool
    lean_scroll_offset: int
    log_lines: collections.deque[tuple[str, str, str]] | list[tuple[str, str, str]]
    log_scroll_offset: int
    auto_follow: bool

    if TYPE_CHECKING:

        @property
        def can_raise_bounds(self) -> bool: ...
        def request_shutdown(self, reason: str = "") -> None: ...
        def toggle_pause(self) -> bool: ...
        def export_diagnostic_snapshot(self) -> Optional[str]: ...
        def _get_lean_theorems(self) -> list[tuple[str, str]]: ...
        def _log(self, text: str, level: str = "info") -> None: ...
        def _compute_layout(
            self,
            height: Optional[int] = None,
            width: Optional[int] = None,
            *,
            show_lean_overlay: Optional[bool] = None,
        ) -> DashboardLayout: ...
        def _log_panel_visible_rows(self) -> int: ...

    def _clamp_lean_scroll(self, visible_rows: Optional[int] = None) -> int:
        """Clamp lean_scroll_offset to valid bounds for the current viewport."""
        if visible_rows is None:
            if self.stdscr is not None:
                visible_rows = self._compute_layout(
                    show_lean_overlay=True
                ).lean_visible_rows
            else:
                visible_rows = 0
        max_offset = max(0, len(self._get_lean_theorems()) - visible_rows)
        self.lean_scroll_offset = max(0, min(self.lean_scroll_offset, max_offset))
        return self.lean_scroll_offset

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
            visible_rows = (
                self._compute_layout(show_lean_overlay=True).lean_visible_rows
                if self.stdscr is not None
                else 0
            )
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
