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
import curses
import json
import os
import queue
import select
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Optional

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if _PROJECT_ROOT not in sys.path:
    sys.path.append(_PROJECT_ROOT)

from dashboard import cli as _dashboard_cli
from dashboard.cli import (
    _ENGINE_NAME,
    __version__,
    _load_engine_metadata,
    parse_args,
)
from dashboard.config import (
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
    _MAX_EXP,
    _MAX_EXPONENT,
    _PREFIX_STOP,
    _SIEVE_LIMIT,
)
from dashboard.lean_status import LeanProofStatus
from dashboard.lifecycle import (
    SHUTDOWN_GRACE_SEC,
    ActionOutcome,
    PipelineAction,
    ProcessGroupRunner,
    RunState,
)
from dashboard.pipeline import LOG_THROTTLE_SEC, PipelineMixin
from dashboard.rendering import (
    HEADER_ART,
    LEAN_THEOREMS,
    MAX_LOG_LINES,
    REFRESH_HZ,
    RenderMixin,
    safe_addstr,
)
from dashboard.telemetry import TelemetryMixin
from dashboard.trace_writer import TraceWriterMixin

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
MAX_BOUND_HISTORY = 100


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
    args: argparse.Namespace, env: Optional[dict[str, str]] = None
) -> list[str]:
    """Run startup bound and signing key preflight checks before Phase 0 lake build."""
    return _dashboard_cli.validate_preflight(
        args,
        env=env,
        bounds_errors=validate_bounds_against_manifest(args),
    )


__all__ = [
    "ActionOutcome",
    "CursesGUI",
    "HAGIS_COHEN_LOWER_BOUND_EXP",
    "HEADER_ART",
    "LEAN_THEOREMS",
    "LOG_THROTTLE_SEC",
    "LeanProofStatus",
    "MANIFEST_TARGET_MIN_EXP",
    "MAX_LOG_LINES",
    "MAX_THROUGHPUT_HIST",
    "PHASE_ICONS",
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
    "get_dashboard_telemetry_interval",
    "main",
    "parse_args",
    "safe_addstr",
    "select",
    "subprocess",
    "validate_bounds_against_manifest",
    "validate_preflight",
]


class CursesGUI(TraceWriterMixin, TelemetryMixin, PipelineMixin, RenderMixin):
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
        self.log_lines = []
        self.log_scroll_offset = 0
        self.auto_follow = True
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
        self.scope_max_exponent = self.max_exponent
        self.scope_notice = self._format_scope_notice(
            self.scope_sieve_limit, self.scope_max_exponent, self.search_exhaustive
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
        self.last_run_success: Optional[bool] = None
        self.last_engine_exit_code: Optional[int] = None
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

    def _bound_history_path(self) -> str:
        """Return the anchored path to logs/bound_history.json."""
        return os.path.join(self.script_dir, "logs", "bound_history.json")

    def _load_bound_history(self) -> list[tuple[int, int, str, float]]:
        """Load persisted bound history from logs/bound_history.json, recovering gracefully on errors."""
        history_path = self._bound_history_path()
        try:
            with open(history_path, "r", encoding="utf-8") as f:
                raw = json.load(f)
        except FileNotFoundError:
            return []
        except (OSError, json.JSONDecodeError, ValueError) as exc:
            self._log(
                f"⚠ Failed to load bound history from {history_path}: {exc}",
                "error",
            )
            return []

        if not isinstance(raw, list):
            self._log(
                f"⚠ Ignoring malformed bound history in {history_path}: expected a JSON list",
                "error",
            )
            return []

        valid: list[tuple[int, int, str, float]] = []
        skipped = 0
        for item in raw:
            bmin: Any
            bmax: Any
            result: Any
            elapsed: Any
            if isinstance(item, dict):
                bmin = item.get("min")
                bmax = item.get("max")
                result = item.get("result")
                elapsed = item.get("elapsed")
            elif isinstance(item, (list, tuple)) and len(item) == 4:
                bmin, bmax, result, elapsed = item
            else:
                skipped += 1
                continue

            if (
                isinstance(bmin, int)
                and not isinstance(bmin, bool)
                and isinstance(bmax, int)
                and not isinstance(bmax, bool)
                and isinstance(result, str)
                and isinstance(elapsed, (int, float))
                and not isinstance(elapsed, bool)
            ):
                valid.append((bmin, bmax, result, float(elapsed)))
            else:
                skipped += 1

        if skipped > 0:
            self._log(
                f"⚠ Skipped {skipped} malformed bound history entr{'y' if skipped == 1 else 'ies'} in {history_path}",
                "error",
            )
        return valid[-MAX_BOUND_HISTORY:]

    def _save_bound_history(self) -> bool:
        """Atomically persist bound_history (capped at MAX_BOUND_HISTORY) to logs/bound_history.json."""
        self.bound_history = self.bound_history[-MAX_BOUND_HISTORY:]
        history_path = self._bound_history_path()
        logs_dir = os.path.dirname(os.path.abspath(history_path))
        payload = [
            {
                "min": bmin,
                "max": bmax,
                "result": result,
                "elapsed": elapsed,
            }
            for bmin, bmax, result, elapsed in list(self.bound_history)
        ]
        tmp_path: Optional[str] = None
        try:
            os.makedirs(logs_dir, exist_ok=True)
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                dir=logs_dir,
                prefix=".bound_history.",
                suffix=".tmp",
                delete=False,
            ) as tmp_file:
                tmp_path = tmp_file.name
                json.dump(payload, tmp_file, indent=2)
                tmp_file.flush()
                os.fsync(tmp_file.fileno())
            os.replace(tmp_path, history_path)
            return True
        except OSError as exc:
            if tmp_path and os.path.exists(tmp_path):
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass
            self._enqueue_log(
                f"⚠ Failed to save bound history to {history_path}: {exc}",
                "error",
            )
            return False

    def _record_bound_history(
        self, bound_min: int, bound_max: int, result: str, elapsed: float
    ) -> None:
        """Append a completed/aborted/failed run entry, cap at MAX_BOUND_HISTORY, and persist."""
        self.bound_history.append((bound_min, bound_max, result, elapsed))
        if len(self.bound_history) > MAX_BOUND_HISTORY:
            self.bound_history = self.bound_history[-MAX_BOUND_HISTORY:]
        self._save_bound_history()

    def export_diagnostic_snapshot(self) -> Optional[str]:
        """Atomically export current dashboard diagnostics to logs/dashboard_snapshot_<timestamp>.json."""
        logs_dir = os.path.join(self.script_dir, "logs")
        ts_slug = time.strftime("%Y%m%d_%H%M%S", time.localtime())
        snapshot_path = os.path.join(logs_dir, f"dashboard_snapshot_{ts_slug}.json")

        lean_status = getattr(self, "lean_status", None)
        payload = {
            "exported_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "state": {
                "run_state": self.run_state.value,
                "current_run": self.current_run,
                "paused": self.paused,
                "phase_num": self.phase_num,
                "phase_text": self.phase_text,
                "status_text": self.status_text,
                "progress_pct": self.progress_pct,
                "processed_text": self.processed_text,
                "rate_text": self.rate_text,
                "eta_text": self.eta_text,
                "qp_found": self.qp_found,
                "last_run_success": self.last_run_success,
                "last_engine_exit_code": self.last_engine_exit_code,
            },
            "scope": {
                "bound_min": self.bound_min,
                "bound_max": self.bound_max,
                "target_bound": self.target_bound,
                "sieve_limit": self.scope_sieve_limit,
                "max_exponent": self.scope_max_exponent,
                "exhaustive": self.search_exhaustive,
                "search_scope_status": self.search_scope_status,
            },
            "pruning": {
                "abundance_pruned": self.abundance_pruned,
                "raycast_pruned": self.raycast_pruned,
                "boundary_pruned": self.boundary_pruned,
                "overflow_count": self.overflow_count,
                "retained_comps": self.retained_comps,
                "pruned_comps": self.pruned_comps,
            },
            "lean_status": {
                "build_ok": getattr(lean_status, "build_ok", None),
                "sorry_count": getattr(lean_status, "sorry_count", 0),
                "axiom_count": getattr(lean_status, "axiom_count", 0),
                "scan_ok": getattr(lean_status, "scan_ok", None),
                "scan_error": getattr(lean_status, "scan_error", None),
                "verified_logic_hash": getattr(
                    lean_status, "verified_logic_hash", None
                ),
                "lean_initialized": self.lean_initialized,
            },
            "bound_history": [
                {
                    "min": bmin,
                    "max": bmax,
                    "result": result,
                    "elapsed": elapsed,
                }
                for bmin, bmax, result, elapsed in list(self.bound_history)
            ],
            "log_lines": [
                {"timestamp": ts, "text": text, "level": level}
                for ts, text, level in list(self.log_lines)
            ],
        }

        tmp_path: Optional[str] = None
        try:
            os.makedirs(logs_dir, exist_ok=True)
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                dir=logs_dir,
                prefix=".dashboard_snapshot.",
                suffix=".tmp",
                delete=False,
            ) as tmp_file:
                tmp_path = tmp_file.name
                json.dump(payload, tmp_file, indent=2)
                tmp_file.flush()
                os.fsync(tmp_file.fileno())
            os.replace(tmp_path, snapshot_path)
            self._log(f"💾 Exported diagnostic snapshot to {snapshot_path}", "success")
            return snapshot_path
        except Exception as exc:
            if tmp_path and os.path.exists(tmp_path):
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass
            self._log(f"✗ Snapshot export failed: {exc}", "error")
            return None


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


if __name__ == "__main__":
    main()
