#!/usr/bin/env python3
"""
UALBF Engine — Curses Dashboard (v4)

A real-time terminal GUI for monitoring the UALBF quasiperfect number search
engine.  Displays live telemetry from all engine subsystems and orchestrates
both the Lean 4 formal proof build and the Rust computational engine.

  • Phase 0  — Lean 4 Build & Proof Verification
  • Phase 1  — Legendre–Cattaneo Sieve (cyclotomic factorization)
  • Phase 2  — Fused DFS Construction & Ray-Casting
  • Lean 4 FFI bridge status (σ, mod-inverse, mod-8 checks)
  • Lock-free active-primes telemetry (AtomicU64 slot array)

Usage:
    python3 run_gui.py --allow-ephemeral-signing-key          # defaults: 10^37 < N < 10^43
    python3 run_gui.py --signing-key-path /path/to/key.hex    # persistent Ed25519 key
    python3 run_gui.py --min 37 --max 40                      # custom range (skips cert)
    python3 run_gui.py --sieve-limit 100000                   # bounded sieve (skips cert)
    python3 run_gui.py --max-exponent 4                       # bounded even exponents (skips cert)
    python3 run_gui.py --min 37 --max 39 --auto-raise         # auto-increment up to manifest ceiling
    python3 run_gui.py --skip-lean-build --allow-ephemeral-signing-key  # skip lake build
    python3 run_gui.py --debug --allow-ephemeral-signing-key  # run without --release

Keybindings:
    q / Q         — Quit the dashboard cleanly (terminating active process groups)
    p / P         — Pause / resume active engine subprocess (SIGSTOP / SIGCONT)
    r / R         — Retry same bounds after failure, or raise bounds & re-run after completion
    s / S / n / N — Skip & raise bounds after failure
    e / E         — Export diagnostic snapshot to logs/dashboard_snapshot_<timestamp>.json
    l / L         — Toggle Lean proof status overlay
    ↑/↓/j/k/PgUp/PgDn/End — Scroll Event Stream logs (or Lean overlay when open)
"""

import argparse
import collections
import curses
import os
import queue
import select
import subprocess
import sys
import threading
import time
from typing import Any

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
_PROJECT_ROOT = os.path.dirname(_SCRIPT_DIR)
if _PROJECT_ROOT not in sys.path:
    sys.path.insert(0, _PROJECT_ROOT)

from dashboard import cli as _dashboard_cli
from dashboard.cli import (
    _ENGINE_NAME,
    __version__,
    _load_engine_metadata,
    parse_args,
)
from dashboard.config import (
    _MAX_EXP,
    _MAX_EXPONENT,
    _PREFIX_STOP,
    _SIEVE_LIMIT,
    HAGIS_COHEN_LOWER_BOUND_EXP,
    MANIFEST_TARGET_MIN_EXP,
    MAX_THROUGHPUT_HIST,
    PHASE_ICONS,
    RE_AB_PRUNED,
    RE_DFS_COMPLETE,
    RE_DFS_TRACE,
    RE_P_ACTIVE,
    RE_P_ACTIVE_TOTAL,
    RE_PREFIXES,
    RE_RETAINED_PRUNED,
    RE_TARGET_BOUND,
    VERIFIED_BASELINE,
    VERIFIED_BASELINE_EXP,
)
from dashboard.lean_status import LeanProofStatus
from dashboard.lifecycle import (
    SHUTDOWN_GRACE_SEC,
    ActionOutcome,
    PipelineAction,
    ProcessGroupRunner,
    RunState,
)
from dashboard.persistence import MAX_BOUND_HISTORY, PersistenceMixin
from dashboard.pipeline import LOG_THROTTLE_SEC, PipelineMixin
from dashboard.rendering import (
    COMPACT_HEADER_TEXT,
    HEADER_ART,
    LEAN_THEOREMS,
    MAX_LOG_LINES,
    REFRESH_HZ,
    RenderMixin,
    build_compact_header,
    build_header_art,
    safe_addstr,
)
from dashboard.telemetry import TelemetryMixin
from dashboard.trace_writer import TraceWriterMixin


def get_dashboard_telemetry_interval() -> int:
    """Read dashboard telemetry refresh interval anchored to _SCRIPT_DIR."""
    return _dashboard_cli.get_dashboard_telemetry_interval(script_dir=_SCRIPT_DIR)


def validate_bounds_against_manifest(args: argparse.Namespace) -> list[str]:
    """Validate requested CLI bounds against bounds_manifest.json ceilings."""
    return _dashboard_cli.validate_bounds_against_manifest(
        args,
        min_exp=MANIFEST_TARGET_MIN_EXP,
        max_exp=_MAX_EXP,
        sieve_limit=_SIEVE_LIMIT,
        max_exponent=_MAX_EXPONENT,
        prefix_stop=_PREFIX_STOP,
    )


def validate_preflight(
    args: argparse.Namespace, env: dict[str, str] | None = None
) -> list[str]:
    """Run startup bound and signing key preflight checks before Phase 0 lake build."""
    return _dashboard_cli.validate_preflight(
        args,
        env=env,
        bounds_errors=validate_bounds_against_manifest(args),
    )


__all__ = [
    "ActionOutcome",
    "COMPACT_HEADER_TEXT",
    "CursesGUI",
    "HAGIS_COHEN_LOWER_BOUND_EXP",
    "HEADER_ART",
    "LEAN_THEOREMS",
    "LOG_THROTTLE_SEC",
    "LeanProofStatus",
    "MANIFEST_TARGET_MIN_EXP",
    "MAX_BOUND_HISTORY",
    "MAX_LOG_LINES",
    "MAX_THROUGHPUT_HIST",
    "PHASE_ICONS",
    "PersistenceMixin",
    "PipelineAction",
    "ProcessGroupRunner",
    "REFRESH_HZ",
    "RE_AB_PRUNED",
    "RE_DFS_COMPLETE",
    "RE_DFS_TRACE",
    "RE_P_ACTIVE",
    "RE_P_ACTIVE_TOTAL",
    "RE_PREFIXES",
    "RE_RETAINED_PRUNED",
    "RE_TARGET_BOUND",
    "RunState",
    "SHUTDOWN_GRACE_SEC",
    "VERIFIED_BASELINE",
    "VERIFIED_BASELINE_EXP",
    "_ENGINE_NAME",
    "__version__",
    "_load_engine_metadata",
    "build_compact_header",
    "build_header_art",
    "get_dashboard_telemetry_interval",
    "main",
    "parse_args",
    "safe_addstr",
    "select",
    "subprocess",
    "validate_bounds_against_manifest",
    "validate_preflight",
]


class CursesGUI(
    PersistenceMixin, TraceWriterMixin, TelemetryMixin, PipelineMixin, RenderMixin
):
    def __init__(self, stdscr, args):
        self.stdscr = stdscr
        self.args = args
        self.is_headless = getattr(args, "headless", False)

        if not self.is_headless:
            curses.curs_set(0)
            self.stdscr.nodelay(True)
            self.stdscr.timeout(int(1000 / REFRESH_HZ))

            # ── Colors ──────────────────────────────────────────────────────
            curses.start_color()
            curses.use_default_colors()
            curses.init_pair(1, curses.COLOR_GREEN, -1)
            curses.init_pair(2, curses.COLOR_YELLOW, -1)
            curses.init_pair(3, curses.COLOR_CYAN, -1)
            curses.init_pair(4, curses.COLOR_MAGENTA, -1)
            curses.init_pair(5, curses.COLOR_BLACK, curses.COLOR_CYAN)
            curses.init_pair(6, curses.COLOR_RED, -1)
            curses.init_pair(7, curses.COLOR_WHITE, -1)
            curses.init_pair(8, curses.COLOR_GREEN, curses.COLOR_BLACK)
            curses.init_pair(9, curses.COLOR_CYAN, curses.COLOR_BLACK)
            curses.init_pair(10, curses.COLOR_BLUE, -1)

            self.C_GREEN = curses.color_pair(1)
            self.C_YELLOW = curses.color_pair(2)
            self.C_CYAN = curses.color_pair(3)
            self.C_MAGENTA = curses.color_pair(4)
            self.C_HEADER = curses.color_pair(5) | curses.A_BOLD
            self.C_RED = curses.color_pair(6)
            self.C_WHITE = curses.color_pair(7)
            self.C_PFILL = curses.color_pair(8)
            self.C_LABEL = curses.color_pair(3) | curses.A_BOLD
            self.C_BOLD = curses.color_pair(7) | curses.A_BOLD
            self.C_BLUE = curses.color_pair(10)
        else:
            self.C_GREEN = self.C_YELLOW = self.C_CYAN = self.C_MAGENTA = 0
            self.C_HEADER = self.C_RED = self.C_WHITE = self.C_PFILL = 0
            self.C_LABEL = self.C_BOLD = self.C_BLUE = 0

        self.queue = queue.Queue()
        self.log_lines: (
            collections.deque[tuple[str, str, str]] | list[tuple[str, str, str]]
        ) = collections.deque(maxlen=MAX_LOG_LINES)
        self.log_scroll_offset = 0
        self.auto_follow = True
        self.input_mode = "none"
        self.search_query = ""
        self.filter_query = getattr(args, "filter", "") or ""
        self.level_filter = "all"
        self.search_match_index: int | None = None
        self.toast_text: str = ""
        self.toast_expires_at: float = 0.0
        self.script_dir = _SCRIPT_DIR

        # ── Bounds ──────────────────────────────────────────────────────
        self.bound_min = args.min
        self.bound_max = args.max
        self.sieve_limit = args.sieve_limit
        self.max_exponent = args.max_exponent
        self.prefix_stop = args.prefix_stop
        self.checkpoint_path = getattr(args, "checkpoint_path", "checkpoint.json")
        self.checkpoint_interval_sec = getattr(args, "checkpoint_interval_sec", 30)
        self.no_resume = getattr(args, "no_resume", False)
        self.threads = getattr(args, "threads", None)
        self.signing_key_path = getattr(args, "signing_key_path", None)
        self.allow_ephemeral_signing_key = getattr(
            args, "allow_ephemeral_signing_key", False
        )
        self.bound_history = (
            self._load_bound_history()
        )  # list of (min, max, result_str, elapsed)
        self.current_run = 0

        # ── Engine State ────────────────────────────────────────────────
        self.phase_num = "0"
        self.phase_text = "Initializing..."
        self.status_text = "Waiting for Lean build..."
        self.eta_text = "—"
        self.rate_text = "—"
        self.processed_text = "0"
        self.progress_pct = 0.0
        self.phase_start = time.time()
        self.global_start = time.time()

        # Domain stats
        self.target_bound = f"10^{self.bound_min} < N < 10^{self.bound_max}"
        self.target_bound_min = str(self.bound_min)
        self.target_bound_max = str(self.bound_max)
        self.search_exhaustive = False
        self.scope_sieve_limit = self.sieve_limit
        self.scope_effective_sieve_limit: int | None = None
        self.scope_max_exponent = self.max_exponent
        self.scope_notice = self._format_scope_notice(
            self.scope_sieve_limit,
            self.scope_max_exponent,
            self.search_exhaustive,
            self.scope_effective_sieve_limit,
        )
        self.search_scope_status = self._format_scope_summary()
        self.verified_floor = VERIFIED_BASELINE
        self.retained_comps = "—"
        self.pruned_comps = "—"
        self.qp_found = 0

        # Pruning stats
        self.abundance_pruned = 0
        self.raycast_pruned = 0
        self.boundary_pruned = 0
        self.overflow_count = 0

        # Lifecycle, state machine & process-group control
        self._state_lock = threading.Lock()
        self.stop_event = threading.Event()
        self.action_queue: queue.Queue[PipelineAction] = queue.Queue()
        self.process_runner = ProcessGroupRunner(stop_event=self.stop_event)
        self._run_state = (
            RunState.RUNNING_ENGINE
            if getattr(args, "skip_lean_build", False)
            else RunState.RUNNING_LEAN
        )
        self.last_run_success: bool | None = None
        self.last_engine_exit_code: int | None = None
        self.paused = False
        self._prev_sigint_handler: Any = None
        self._prev_sigterm_handler: Any = None
        self._signals_installed = False

        # Lean
        self.lean_project = os.path.normpath(
            os.path.join(self.script_dir, "..", "lean4-proofs")
        )
        self.lean_status = LeanProofStatus(
            self.lean_project,
            runner=self.process_runner,
            stop_event=self.stop_event,
        )
        self.lean_initialized = False
        self.skip_next_lean_build = False
        self.show_lean_overlay = False
        self.lean_scroll_offset = 0

        # Active primes
        self.active_primes_str = "—"
        self.active_primes_cnt = 0

        # Throughput
        self.throughput_hist = []
        self.last_throughput_t = time.time()
        self.last_processed_n = 0

        self.is_indeterminate = False

        # ── Launch ──────────────────────────────────────────────────────
        self._pipeline_thread = threading.Thread(
            target=self._run_pipeline, daemon=False
        )
        self._pipeline_thread.start()
        self._draw_loop()
        if self._pipeline_thread.is_alive():
            self._pipeline_thread.join(timeout=SHUTDOWN_GRACE_SEC + 2.0)
        self._process_queue()

    def _get_lean_theorems(self) -> list[tuple[str, str]]:
        """Return module-level LEAN_THEOREMS (preserving monkeypatchability)."""
        return LEAN_THEOREMS


def main() -> None:
    args = parse_args()
    preflight_errors = validate_preflight(args)
    if preflight_errors:
        for err in preflight_errors:
            print(f"ERROR: {err}", file=sys.stderr)
        sys.exit(2)
    if getattr(args, "headless", False):
        gui = CursesGUI(None, args)
        exit_code = gui.get_headless_exit_code()
        if exit_code != 0:
            sys.exit(exit_code)
    else:
        curses.wrapper(lambda stdscr: CursesGUI(stdscr, args))


if __name__ == "__main__":  # pragma: no cover
    main()
