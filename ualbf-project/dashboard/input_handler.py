"""Interactive keyboard input and viewport scroll-clamping mixin for the dashboard."""

from __future__ import annotations

import collections
import curses
import queue
from typing import TYPE_CHECKING, Any

from dashboard.config import _MAX_EXP
from dashboard.layout import DashboardLayout
from dashboard.lifecycle import PipelineAction, RunState
from dashboard.log_filter import (
    filter_log_entries,
    find_search_matches,
    next_level_preset,
    select_nearest_match,
    select_next_match,
)

_ENTER_KEYS = (curses.KEY_ENTER, 10, 13)
_BACKSPACE_KEYS = (curses.KEY_BACKSPACE, 127, 8)
_ESC_KEY = 27
_SHIFT_F3_KEY = getattr(curses, "KEY_F15", curses.KEY_F0 + 15)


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
    input_mode: str
    search_query: str
    filter_query: str
    level_filter: str
    search_match_index: int | None

    if TYPE_CHECKING:

        @property
        def can_raise_bounds(self) -> bool: ...
        def request_shutdown(self, reason: str = "") -> None: ...
        def toggle_pause(self) -> bool: ...
        def export_diagnostic_snapshot(self) -> str | None: ...
        def _get_lean_theorems(self) -> list[tuple[str, str]]: ...
        def _log(self, text: str, level: str = "info") -> None: ...
        def _compute_layout(
            self,
            height: int | None = None,
            width: int | None = None,
            *,
            show_lean_overlay: bool | None = None,
        ) -> DashboardLayout: ...
        def _log_panel_visible_rows(self) -> int: ...

    def _get_filtered_log_lines(self) -> list[tuple[str, str, str]]:
        """Return log_lines filtered by active level preset and live filter query."""
        return filter_log_entries(
            self.log_lines,
            filter_query=getattr(self, "filter_query", ""),
            level_preset=getattr(self, "level_filter", "all"),
        )

    def _clamp_lean_scroll(self, visible_rows: int | None = None) -> int:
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

    def _clamp_log_scroll(
        self,
        visible_rows: int | None = None,
        filtered_count: int | None = None,
    ) -> int:
        """Clamp log_scroll_offset to valid bounds for the filtered Event Stream view."""
        if visible_rows is None:
            visible_rows = self._log_panel_visible_rows()
        total = (
            filtered_count
            if filtered_count is not None
            else len(self._get_filtered_log_lines())
        )
        max_offset = max(0, total - visible_rows)
        if self.auto_follow:
            self.log_scroll_offset = max_offset
        else:
            self.log_scroll_offset = max(0, min(self.log_scroll_offset, max_offset))
        return self.log_scroll_offset

    def _scroll_to_log_index(
        self,
        target_index: int,
        visible_rows: int | None = None,
        filtered_count: int | None = None,
    ) -> None:
        """Ensure target_index in the filtered log view is visible and disable auto_follow."""
        if visible_rows is None:
            visible_rows = self._log_panel_visible_rows()
        total = (
            filtered_count
            if filtered_count is not None
            else len(self._get_filtered_log_lines())
        )
        max_offset = max(0, total - visible_rows)
        self.auto_follow = False
        if visible_rows <= 0:
            self.log_scroll_offset = 0
            return
        if target_index < self.log_scroll_offset:
            self.log_scroll_offset = target_index
        elif target_index >= self.log_scroll_offset + visible_rows:
            self.log_scroll_offset = target_index - visible_rows + 1
        self.log_scroll_offset = max(0, min(self.log_scroll_offset, max_offset))

    def _jump_to_search_match(
        self, *, nearest: bool = False, backwards: bool = False
    ) -> int | None:
        """Update search_match_index and scroll Event Stream to the chosen match."""
        query = getattr(self, "search_query", "")
        filtered = self._get_filtered_log_lines()
        matches = find_search_matches(filtered, query)
        if not matches:
            self.search_match_index = None
            return None
        visible_rows = self._log_panel_visible_rows()
        if nearest:
            max_offset = max(0, len(filtered) - visible_rows)
            view_start = max_offset if self.auto_follow else self.log_scroll_offset
            chosen = select_nearest_match(
                matches,
                view_start,
                visible_rows,
                prefer_end=self.auto_follow,
            )
        else:
            chosen = select_next_match(
                matches,
                getattr(self, "search_match_index", None),
                backwards=backwards,
            )
        self.search_match_index = chosen
        if chosen is not None:
            self._scroll_to_log_index(
                chosen,
                visible_rows=visible_rows,
                filtered_count=len(filtered),
            )
        return chosen

    def _reconcile_after_view_change(self) -> None:
        """Clamp scroll offset and reconcile search_match_index after filter/level changes."""
        filtered = self._get_filtered_log_lines()
        visible_rows = self._log_panel_visible_rows()
        self._clamp_log_scroll(visible_rows, filtered_count=len(filtered))
        query = getattr(self, "search_query", "")
        if not query:
            self.search_match_index = None
            return
        matches = find_search_matches(filtered, query)
        if not matches:
            self.search_match_index = None
        elif getattr(self, "search_match_index", None) not in matches:
            self.search_match_index = select_nearest_match(
                matches,
                self.log_scroll_offset,
                visible_rows,
                prefer_end=self.auto_follow,
            )

    def _handle_modal_input_key(self, key: int) -> None:
        """Process a keypress while search or filter input mode is active."""
        mode = getattr(self, "input_mode", "none")
        if key == curses.KEY_RESIZE:
            if self.stdscr is not None:
                self.stdscr.clear()
            self._clamp_lean_scroll()
            self._clamp_log_scroll()
            return
        if key == _ESC_KEY:
            self.input_mode = "none"
            if mode == "search":
                self.search_query = ""
                self.search_match_index = None
            elif mode == "filter":
                self.filter_query = ""
                self._reconcile_after_view_change()
            return
        if key in _ENTER_KEYS:
            self.input_mode = "none"
            return
        if mode == "search" and key == curses.KEY_F3:
            self._jump_to_search_match(nearest=False, backwards=False)
            return
        if mode == "search" and key == _SHIFT_F3_KEY:
            self._jump_to_search_match(nearest=False, backwards=True)
            return
        if key in _BACKSPACE_KEYS:
            if mode == "search":
                self.search_query = getattr(self, "search_query", "")[:-1]
                self._jump_to_search_match(nearest=True)
            elif mode == "filter":
                self.filter_query = getattr(self, "filter_query", "")[:-1]
                self._reconcile_after_view_change()
            return
        if 32 <= key <= 126:
            ch = chr(key)
            if mode == "search":
                self.search_query = getattr(self, "search_query", "") + ch
                self._jump_to_search_match(nearest=True)
            elif mode == "filter":
                self.filter_query = getattr(self, "filter_query", "") + ch
                self._reconcile_after_view_change()

    def handle_key(self, key: int) -> None:
        """Process a single keypress in interactive mode."""
        if getattr(self, "input_mode", "none") in ("search", "filter"):
            self._handle_modal_input_key(key)
            return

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
            if key == _ESC_KEY:
                self.show_lean_overlay = False
            elif key in (curses.KEY_UP, ord("k")):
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
        elif key == ord("/"):
            self.input_mode = "search"
        elif key == curses.KEY_F3:
            if getattr(self, "search_query", ""):
                self._jump_to_search_match(nearest=False, backwards=False)
            else:
                self.input_mode = "search"
        elif key == _SHIFT_F3_KEY:
            if getattr(self, "search_query", ""):
                self._jump_to_search_match(nearest=False, backwards=True)
        elif key in (ord("\\"), curses.KEY_F4):
            self.input_mode = "filter"
        elif key in (ord("v"), ord("V")):
            self.level_filter = next_level_preset(getattr(self, "level_filter", "all"))
            self._reconcile_after_view_change()
        elif key in (
            curses.KEY_UP,
            curses.KEY_DOWN,
            ord("k"),
            ord("j"),
            curses.KEY_PPAGE,
            curses.KEY_NPAGE,
            curses.KEY_HOME,
            curses.KEY_END,
        ):
            visible_rows = self._log_panel_visible_rows()
            filtered_len = len(self._get_filtered_log_lines())
            max_offset = max(0, filtered_len - visible_rows)
            page_step = max(1, visible_rows)
            if key == curses.KEY_HOME:
                self.auto_follow = False
                self.log_scroll_offset = 0
            elif key == curses.KEY_END:
                self.auto_follow = True
                self._clamp_log_scroll(visible_rows, filtered_count=filtered_len)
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
