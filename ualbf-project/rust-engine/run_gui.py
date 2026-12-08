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
    l / L         — Toggle Lean proof status overlay
    ↑/↓/j/k/PgUp/PgDn/End — Scroll Event Stream logs (or Lean overlay when open)
"""

import curses
import re
import signal
import subprocess
import threading
import queue
import sys
import time
import os
import argparse
from typing import Any, Optional

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if _PROJECT_ROOT not in sys.path:
    sys.path.append(_PROJECT_ROOT)

import cert_util
import select
import time_utils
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
from dashboard.telemetry import TelemetryMixin
from dashboard.trace_writer import TraceWriterMixin

# ═══════════════════════════════════════════════════════════════════════════════
#  Constants
# ═══════════════════════════════════════════════════════════════════════════════

import json

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def _load_engine_metadata() -> tuple[str, str]:
    """Read engine package name and version from Cargo.toml using stdlib only."""
    cargo_toml = os.path.join(_SCRIPT_DIR, "Cargo.toml")
    try:
        with open(cargo_toml, "rb") as f:
            raw = f.read()
        try:
            import tomllib

            pkg = tomllib.loads(raw.decode("utf-8")).get("package", {})
            name = str(pkg.get("name", "ualbf_engine"))
            version = str(pkg.get("version", "0.1.0"))
            return name, version
        except ImportError:
            text = raw.decode("utf-8")
            m_pkg = re.search(r"(?ms)^\[package\]\s*(.*?)(?:^\[|\Z)", text)
            section = m_pkg.group(1) if m_pkg else text
            m_name = re.search(r'(?m)^name\s*=\s*"([^"]+)"', section)
            m_ver = re.search(r'(?m)^version\s*=\s*"([^"]+)"', section)
            return (
                m_name.group(1) if m_name else "ualbf_engine",
                m_ver.group(1) if m_ver else "0.1.0",
            )
    except Exception:
        return "ualbf_engine", "0.1.0"


_ENGINE_NAME, __version__ = _load_engine_metadata()


def get_dashboard_telemetry_interval():
    profile_path = os.path.join(_SCRIPT_DIR, "profile.json")
    try:
        with open(profile_path, "r", encoding="utf-8") as f:
            p = json.load(f)
            return p.get("dashboard_telemetry_interval_ms", 250)
    except (OSError, json.JSONDecodeError):
        return 250


REFRESH_HZ = (
    1000 / get_dashboard_telemetry_interval()
)  # UI refresh rate (frames per second)
LOG_THROTTLE_SEC = 5.0  # minimum interval between log file writes
MAX_LOG_LINES = 300  # scrollback buffer for the live event stream

LEAN_THEOREMS = []
for _thm in cert_util.CORE_THEOREMS:
    _parts = _thm.split(".")
    _name = _parts[-1]
    _module = "/".join(_parts[1:-1]) + ".lean"
    LEAN_THEOREMS.append((_name, _module))

__all__ = [
    "CursesGUI",
    "HAGIS_COHEN_LOWER_BOUND_EXP",
    "HEADER_ART",
    "LEAN_THEOREMS",
    "LeanProofStatus",
    "MANIFEST_TARGET_MIN_EXP",
    "PHASE_ICONS",
    "PipelineAction",
    "ProcessGroupRunner",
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
    "main",
    "parse_args",
    "safe_addstr",
    "validate_bounds_against_manifest",
    "validate_preflight",
]

# ═══════════════════════════════════════════════════════════════════════════════
#  ASCII Header
# ═══════════════════════════════════════════════════════════════════════════════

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

# ═══════════════════════════════════════════════════════════════════════════════
#  CLI Argument Parsing
# ═══════════════════════════════════════════════════════════════════════════════


def parse_args(argv=None):
    p = argparse.ArgumentParser(description="UALBF Engine Dashboard — Lean4 + Rust")
    p.add_argument(
        "--version",
        action="version",
        version=f"%(prog)s {__version__} ({_ENGINE_NAME})",
    )
    p.add_argument(
        "--min",
        type=int,
        default=VERIFIED_BASELINE_EXP,
        help=f"Lower bound exponent (default: {VERIFIED_BASELINE_EXP} → 10^{VERIFIED_BASELINE_EXP})",
    )
    p.add_argument(
        "--max",
        type=int,
        default=_MAX_EXP,
        help=f"Upper bound exponent (default: {_MAX_EXP} → 10^{_MAX_EXP})",
    )
    p.add_argument(
        "--sieve-limit",
        type=int,
        default=_SIEVE_LIMIT,
        help=f"Prime sieve upper limit (default: {_SIEVE_LIMIT})",
    )
    p.add_argument(
        "--max-exponent",
        type=int,
        default=_MAX_EXPONENT,
        help=f"Maximum even exponent for prime powers (default: {_MAX_EXPONENT})",
    )
    p.add_argument(
        "--prefix-stop",
        type=int,
        default=_PREFIX_STOP,
        help=f"Prefix stop threshold (default: {_PREFIX_STOP})",
    )
    p.add_argument(
        "--auto-raise",
        action="store_true",
        help="Auto-increment bounds and re-run after success",
    )
    p.add_argument(
        "--raise-step",
        type=int,
        default=2,
        help="Exponent increment per auto-raise (default: 2)",
    )
    p.add_argument(
        "--skip-lean-build",
        action="store_true",
        help="Skip the Lean 4 lake build phase",
    )
    p.add_argument(
        "--debug", action="store_true", help="Run Rust engine without --release"
    )
    p.add_argument(
        "--headless",
        action="store_true",
        help="Run without curses GUI, outputting logs to stdout",
    )
    p.add_argument(
        "--checkpoint-path",
        type=str,
        default="checkpoint.json",
        help="Path to standalone checkpoint file (default: checkpoint.json)",
    )
    p.add_argument(
        "--checkpoint-interval-sec",
        type=int,
        default=30,
        help="Periodic checkpoint flush interval in seconds (default: 30)",
    )
    p.add_argument(
        "--no-resume",
        action="store_true",
        help="Disable automatic resume from an existing checkpoint and start fresh",
    )
    p.add_argument(
        "--threads",
        type=int,
        default=None,
        help="Maximum number of Rayon worker threads (default: all available cores)",
    )
    p.add_argument(
        "--signing-key-path",
        type=str,
        default=None,
        help="Path to Ed25519 signing key file (forwarded to Rust engine)",
    )
    p.add_argument(
        "--allow-ephemeral-signing-key",
        action="store_true",
        help="Allow generating an ephemeral Ed25519 signing key for local testing",
    )
    args = p.parse_args(argv)
    if args.threads is not None and args.threads < 1:
        p.error("--threads must be at least 1")
    return args


def validate_bounds_against_manifest(args: argparse.Namespace) -> list[str]:
    """Validate requested CLI bounds against ualbf-project/bounds_manifest.json ceilings."""
    errors: list[str] = []
    if args.max < args.min:
        errors.append(
            f"Empty search range: --max ({args.max}) is less than --min ({args.min})."
        )
    if args.min < MANIFEST_TARGET_MIN_EXP:
        errors.append(
            f"--min ({args.min}) is below the bounds_manifest.json floor of "
            f"{MANIFEST_TARGET_MIN_EXP}."
        )
    if args.max > _MAX_EXP:
        errors.append(
            f"--max ({args.max}) exceeds the bounds_manifest.json ceiling of "
            f"{_MAX_EXP}."
        )
    if args.prefix_stop < 0 or args.prefix_stop > _PREFIX_STOP:
        errors.append(
            f"--prefix-stop ({args.prefix_stop}) must be between 0 and the "
            f"bounds_manifest.json ceiling of {_PREFIX_STOP}."
        )
    if args.sieve_limit < 0:
        errors.append(f"--sieve-limit ({args.sieve_limit}) must be non-negative.")
    elif _SIEVE_LIMIT > 0 and args.sieve_limit > _SIEVE_LIMIT:
        errors.append(
            f"--sieve-limit ({args.sieve_limit}) exceeds the bounds_manifest.json "
            f"ceiling of {_SIEVE_LIMIT}."
        )
    if args.max_exponent < 0:
        errors.append(f"--max-exponent ({args.max_exponent}) must be non-negative.")
    elif _MAX_EXPONENT > 0 and args.max_exponent > _MAX_EXPONENT:
        errors.append(
            f"--max-exponent ({args.max_exponent}) exceeds the bounds_manifest.json "
            f"ceiling of {_MAX_EXPONENT}."
        )
    if getattr(args, "auto_raise", False) and getattr(args, "raise_step", 2) < 1:
        errors.append(
            f"--raise-step ({args.raise_step}) must be at least 1 when --auto-raise is set."
        )
    return errors


def validate_preflight(
    args: argparse.Namespace, env: Optional[dict[str, str]] = None
) -> list[str]:
    """Run startup bound and signing key preflight checks before Phase 0 lake build."""
    env_map = os.environ if env is None else env
    errors = validate_bounds_against_manifest(args)

    signing_key_path = getattr(args, "signing_key_path", None)
    if signing_key_path is not None:
        signing_key_path = signing_key_path.strip() or None
    env_key_path = env_map.get("UALBF_SIGNING_KEY_PATH", "").strip() or None
    effective_key_path = signing_key_path or env_key_path
    allow_ephemeral = bool(getattr(args, "allow_ephemeral_signing_key", False))

    key_source = "--signing-key-path" if signing_key_path else "UALBF_SIGNING_KEY_PATH"
    if effective_key_path and not os.path.isfile(effective_key_path):
        errors.append(
            f"{key_source} '{effective_key_path}' does not exist or is not a file."
        )

    skip_cert_env = env_map.get("UALBF_SKIP_CERT", "").strip().lower() in (
        "1",
        "true",
    )
    requires_cert = (
        args.min == MANIFEST_TARGET_MIN_EXP
        and args.max == _MAX_EXP
        and args.sieve_limit == 0
        and args.max_exponent == 0
        and not skip_cert_env
    )
    if requires_cert and not effective_key_path and not allow_ephemeral:
        errors.append(
            "No Ed25519 signing key configured for default certificate-producing bounds. "
            "Pass --signing-key-path <path> (or set UALBF_SIGNING_KEY_PATH), "
            "or pass --allow-ephemeral-signing-key for local testing."
        )
    return errors


# ═══════════════════════════════════════════════════════════════════════════════
#  Helper: safe addstr (never crash on write-past-edge)
# ═══════════════════════════════════════════════════════════════════════════════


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


# ═══════════════════════════════════════════════════════════════════════════════
#  CursesGUI
# ═══════════════════════════════════════════════════════════════════════════════


class CursesGUI(TraceWriterMixin, TelemetryMixin):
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
        self.bound_history = []  # list of (min, max, result_str, elapsed)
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
        self.script_dir = os.path.dirname(os.path.abspath(__file__))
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

    # ═══════════════════════════════════════════════════════════════════
    #  RunState properties & shutdown coordination
    # ═══════════════════════════════════════════════════════════════════

    @property
    def run_state(self) -> RunState:
        with self._state_lock:
            return self._run_state

    @run_state.setter
    def run_state(self, state: RunState) -> None:
        with self._state_lock:
            self._run_state = state

    @property
    def running(self) -> bool:
        return not self.stop_event.is_set() and self.run_state != RunState.SHUTTING_DOWN

    @running.setter
    def running(self, value: bool) -> None:
        if not value:
            self.request_shutdown()

    @property
    def finished(self) -> bool:
        return self.run_state == RunState.COMPLETED

    @finished.setter
    def finished(self, value: bool) -> None:
        if value and self.run_state != RunState.SHUTTING_DOWN:
            self.run_state = RunState.COMPLETED

    @property
    def awaiting_rerun(self) -> bool:
        return self.run_state in (
            RunState.COMPLETED,
            RunState.FAILED_LEAN,
            RunState.FAILED_ENGINE,
        )

    @property
    def can_raise_bounds(self) -> bool:
        """Return True if the upper bound can still be raised below the manifest ceiling."""
        return self.bound_max < _MAX_EXP

    def _enqueue_log(self, text: str, level: str = "info") -> None:
        """Enqueue a log message from worker threads for main-thread rendering."""
        self.queue.put({"type": "log", "text": text, "level": level})

    def request_shutdown(self, reason: str = "") -> None:
        """Signal the dashboard and pipeline worker to shut down cleanly."""
        self.run_state = RunState.SHUTTING_DOWN
        self.status_text = (
            f"Shutting down ({reason})..." if reason else "Shutting down..."
        )
        self.stop_event.set()
        self.action_queue.put(PipelineAction.QUIT)

    def shutdown(self, grace_seconds: float = SHUTDOWN_GRACE_SEC) -> None:
        """Terminate any active process group and join the pipeline worker thread."""
        if self.run_state in (RunState.RUNNING_LEAN, RunState.RUNNING_ENGINE):
            self.run_state = RunState.SHUTTING_DOWN
        self.stop_event.set()
        self.action_queue.put(PipelineAction.QUIT)
        self.process_runner.terminate_active(grace_seconds=grace_seconds)
        self.paused = False
        if (
            hasattr(self, "_pipeline_thread")
            and self._pipeline_thread.is_alive()
            and threading.current_thread() is not self._pipeline_thread
        ):
            self._pipeline_thread.join(timeout=grace_seconds + 2.0)

    def _install_signal_handlers(self) -> None:
        """Register SIGINT and SIGTERM handlers on the main thread."""
        if threading.current_thread() is not threading.main_thread():
            return

        def _handle_signal(signum: int, _frame: Any) -> None:
            try:
                sig_name = signal.Signals(signum).name
            except ValueError:
                sig_name = str(signum)
            self.request_shutdown(reason=sig_name)

        self._prev_sigint_handler = signal.getsignal(signal.SIGINT)
        self._prev_sigterm_handler = signal.getsignal(signal.SIGTERM)
        signal.signal(signal.SIGINT, _handle_signal)
        signal.signal(signal.SIGTERM, _handle_signal)
        self._signals_installed = True

    def _restore_signal_handlers(self) -> None:
        """Restore previously registered SIGINT and SIGTERM handlers."""
        if (
            not self._signals_installed
            or threading.current_thread() is not threading.main_thread()
        ):
            return
        if self._prev_sigint_handler is not None:
            signal.signal(signal.SIGINT, self._prev_sigint_handler)
        if self._prev_sigterm_handler is not None:
            signal.signal(signal.SIGTERM, self._prev_sigterm_handler)
        self._signals_installed = False

    def toggle_pause(self) -> bool:
        """Toggle SIGSTOP/SIGCONT pause on the active engine process group."""
        if not hasattr(signal, "SIGSTOP") or not hasattr(signal, "SIGCONT"):
            return False
        if self.run_state != RunState.RUNNING_ENGINE:
            return False
        if not self.paused:
            if self.process_runner.pause_active():
                self.paused = True
                self._log(
                    "⏸ Engine paused (SIGSTOP) — press 'p' to resume",
                    "phase",
                )
                return True
            return False
        resumed = self.process_runner.resume_active()
        self.paused = False
        if resumed:
            self._log("▶ Engine resumed (SIGCONT)", "phase")
        return resumed

    def _drain_pending_actions(self) -> bool:
        """Discard stale non-QUIT actions; return True if QUIT was seen."""
        saw_quit = False
        while True:
            try:
                action = self.action_queue.get_nowait()
            except queue.Empty:
                break
            if action == PipelineAction.QUIT:
                saw_quit = True
        return saw_quit

    def apply_action(self, action: PipelineAction) -> ActionOutcome:
        """Apply a post-run user action and return a tri-state ActionOutcome."""
        if action == PipelineAction.QUIT:
            self.request_shutdown()
            return ActionOutcome.EXIT
        if action == PipelineAction.RETRY:
            self._enqueue_log(
                f"↻ Retrying bounds → 10^{self.bound_min} < N < 10^{self.bound_max}",
                "phase",
            )
            self._reset_engine_stats()
            return ActionOutcome.RERUN
        if action == PipelineAction.RAISE_AND_RERUN:
            if not self.can_raise_bounds:
                self._enqueue_log(
                    f"■ Cannot raise bounds: upper bound already reached manifest ceiling 10^{_MAX_EXP}.",
                    "phase",
                )
                return ActionOutcome.STAY_IDLE
            self.bound_min = self.bound_max
            self.bound_max = min(self.bound_max + self.args.raise_step, _MAX_EXP)
            self._enqueue_log(
                f"▲ Raising bounds → 10^{self.bound_min} < N < 10^{self.bound_max}",
                "phase",
            )
            self._reset_engine_stats()
            return ActionOutcome.RERUN
        return ActionOutcome.STAY_IDLE

    # ═══════════════════════════════════════════════════════════════════
    #  Full pipeline: Lean build → Lean scan → Rust engine
    # ═══════════════════════════════════════════════════════════════════

    def get_headless_exit_code(self) -> int:
        """Compute the process exit code for --headless runs."""
        if self.last_run_success is True:
            return 0
        code = self.last_engine_exit_code
        if code is not None and code != 0:
            return code if code > 0 else 128 + abs(code)
        return 1

    def _run_pipeline(self):
        """Orchestrate the full Lean+Rust pipeline."""
        try:
            while not self.stop_event.is_set():
                if self._drain_pending_actions():
                    self.request_shutdown()
                    break

                self.current_run += 1
                self.last_engine_exit_code = None
                run_start = time.time()

                # Phase 0a: Lean Build
                if not self.args.skip_lean_build:
                    self.run_state = RunState.RUNNING_LEAN
                    self.queue.put(
                        {
                            "type": "json_progress",
                            "event": {
                                "event": "phase",
                                "phase": 0,
                                "name": "Lean 4 Build & Verification",
                            },
                        }
                    )
                    self.lean_status.run_lake_build(self.lean_project, self.queue)
                else:
                    self.lean_status.build_ok = True
                    self.queue.put({"type": "lean_build", "sub": "SKIPPED"})

                if self.stop_event.is_set() or self.run_state == RunState.SHUTTING_DOWN:
                    elapsed = time.time() - run_start
                    self.bound_history.append(
                        (self.bound_min, self.bound_max, "⏹ Aborted", elapsed)
                    )
                    break

                # Phase 0b: Scan Lean proofs
                self.lean_status.scan()
                self.queue.put(
                    {
                        "type": "lean_scan",
                        "sorry": self.lean_status.sorry_count,
                        "axiom": self.lean_status.axiom_count,
                        "scan_ok": getattr(self.lean_status, "scan_ok", None),
                        "scan_error": getattr(self.lean_status, "scan_error", None),
                    }
                )

                # Phase 1-4: Rust engine
                if self.lean_status.build_ok is not False:
                    self.run_state = RunState.RUNNING_ENGINE
                    run_success = self._run_engine(not self.args.debug)
                    failure_state = RunState.FAILED_ENGINE
                else:
                    self.last_engine_exit_code = None
                    self.queue.put(
                        {
                            "type": "error",
                            "msg": "Lean build failed — cannot launch Rust engine",
                        }
                    )
                    run_success = False
                    failure_state = RunState.FAILED_LEAN

                elapsed = time.time() - run_start
                if run_success:
                    result = "✓ Complete"
                    self.verified_floor = f"10^{self.bound_max} (this session)"
                    scope_kind = (
                        "exhaustive" if self.search_exhaustive else "non-exhaustive"
                    )
                    self.search_scope_status = (
                        f"10^{self.bound_min}..10^{self.bound_max} ({scope_kind})"
                    )
                elif (
                    self.stop_event.is_set() or self.run_state == RunState.SHUTTING_DOWN
                ):
                    result = "⏹ Aborted"
                else:
                    result = "✗ Failed"
                self.bound_history.append(
                    (self.bound_min, self.bound_max, result, elapsed)
                )

                if self.stop_event.is_set() or self.run_state == RunState.SHUTTING_DOWN:
                    break

                self.last_run_success = run_success
                self.run_state = RunState.COMPLETED if run_success else failure_state

                # Auto-raise or wait for explicit user action
                if self.args.auto_raise and run_success:
                    if not self.can_raise_bounds:
                        self._enqueue_log(
                            f"■ Auto-raise stopped: upper bound reached manifest ceiling 10^{_MAX_EXP}.",
                            "phase",
                        )
                    else:
                        self.bound_min = self.bound_max
                        self.bound_max = min(
                            self.bound_max + self.args.raise_step, _MAX_EXP
                        )
                        self.target_bound = (
                            f"10^{self.bound_min} < N < 10^{self.bound_max}"
                        )
                        self._enqueue_log(
                            f"▲ Auto-raising bounds → 10^{self.bound_min} < N < 10^{self.bound_max}",
                            "phase",
                        )
                        self._reset_engine_stats()
                        continue

                if getattr(self, "is_headless", False):
                    self.stop_event.set()
                    break

                if self._drain_pending_actions():
                    self.request_shutdown()
                    break

                outcome = ActionOutcome.EXIT
                while not self.stop_event.is_set():
                    try:
                        action = self.action_queue.get(timeout=0.1)
                    except queue.Empty:
                        continue
                    outcome = self.apply_action(action)
                    if outcome == ActionOutcome.STAY_IDLE:
                        continue
                    break

                if outcome != ActionOutcome.RERUN or self.stop_event.is_set():
                    break
        except Exception as e:
            self.last_run_success = False
            self.queue.put({"type": "error", "msg": f"Pipeline error: {e}"})
            if getattr(self, "is_headless", False):
                self.stop_event.set()

    @staticmethod
    def _format_scope_notice(sieve_limit, max_exponent, exhaustive):
        if exhaustive:
            return f"Search scope (exhaustive): p < {sieve_limit}, e <= {max_exponent}."
        return (
            f"Search scope (non-exhaustive): p < {sieve_limit}, e <= {max_exponent}. "
            "This run is NOT an exhaustive search of the target interval."
        )

    def _format_scope_summary(self):
        scope_kind = "exhaustive" if self.search_exhaustive else "non-exhaustive"
        return f"p < {self.scope_sieve_limit}, e <= {self.scope_max_exponent} ({scope_kind})"

    def _reset_engine_stats(self):
        self.paused = False
        self.abundance_pruned = 0
        self.overflow_count = 0
        self.progress_pct = 0.0
        self.processed_text = "0"
        self.throughput_hist = []
        self.retained_comps = "—"
        self.pruned_comps = "—"
        self.search_exhaustive = False
        self.scope_sieve_limit = self.sieve_limit
        self.scope_max_exponent = self.max_exponent
        self.scope_notice = self._format_scope_notice(
            self.scope_sieve_limit, self.scope_max_exponent, self.search_exhaustive
        )
        self.search_scope_status = self._format_scope_summary()
        self.target_bound = f"10^{self.bound_min} < N < 10^{self.bound_max}"

    # ═══════════════════════════════════════════════════════════════════
    #  Engine subprocess + structured trace log writer
    # ═══════════════════════════════════════════════════════════════════

    def _run_engine(self, release: bool):
        cmd = ["cargo", "run"]
        if release:
            cmd.append("--release")
        cmd.extend(["--features", "signing"])

        engine_args: list[str] = []
        if self.signing_key_path:
            engine_args.extend(["--signing-key-path", self.signing_key_path])
        if self.allow_ephemeral_signing_key:
            engine_args.append("--allow-ephemeral-signing-key")
        if engine_args:
            cmd.append("--")
            cmd.extend(engine_args)

        logs_dir = os.path.join(self.script_dir, "logs")
        os.makedirs(logs_dir, exist_ok=True)

        log_path = os.path.join(logs_dir, "engine_trace.log")
        last_log_time = 0.0
        log_buffer: list[str] = []
        run_start_time = time.time()

        csv_path = os.path.join(logs_dir, "engine_data_export.csv")
        exec_results_path = os.path.join(logs_dir, "execution_results.txt")
        run_output_path = os.path.join(logs_dir, "run_output.log")

        # Track state for structured trace output
        sieve_diag = {}  # collects Sieve|DIAG messages for Phase 1 box
        phase1_start_time = None
        phase2_start_time = None
        run_exhaustive = False
        run_sieve_limit = self.sieve_limit
        run_max_exponent = self.max_exponent

        log_file = None
        csv_file = None
        exec_results_file = None
        run_output_file = None
        process: Optional[subprocess.Popen[Any]] = None

        try:
            if self.stop_event.is_set():
                return False

            # Check if we need to write the file header (first run ever)
            write_header = (
                not os.path.exists(log_path) or os.path.getsize(log_path) == 0
            )
            log_file = open(log_path, "a")

            if write_header:
                self._trace_write_file_header(log_file)

            self._trace_write_run_header(log_file, cmd)
            log_file.flush()

            write_csv_header = (
                not os.path.exists(csv_path) or os.path.getsize(csv_path) == 0
            )
            csv_file = open(csv_path, "a")
            exec_results_file = open(exec_results_path, "a")
            run_output_file = open(run_output_path, "a")
            if write_csv_header:
                csv_file.write(
                    "timestamp,event_type,attribute1,attribute2,attribute3,factors\n"
                )

            env = os.environ.copy()
            if self.args.debug:
                env["RUST_BACKTRACE"] = "1"
            else:
                env.pop("RUST_BACKTRACE", None)
            env["UALBF_TARGET_MIN_LOG10"] = str(self.bound_min)
            env["UALBF_TARGET_MAX_LOG10"] = str(self.bound_max)
            env["UALBF_SIEVE_LIMIT"] = str(self.sieve_limit)
            env["UALBF_MAX_EXPONENT"] = str(self.max_exponent)
            env["UALBF_PREFIX_STOP_THRESHOLD"] = str(self.prefix_stop)
            env["UALBF_CHECKPOINT_PATH"] = str(self.checkpoint_path)
            env["UALBF_CHECKPOINT_INTERVAL_SEC"] = str(self.checkpoint_interval_sec)
            env["UALBF_NO_RESUME"] = "1" if self.no_resume else "0"
            if self.threads is not None:
                env["UALBF_THREADS"] = str(self.threads)

            process = self.process_runner.start(
                cmd,
                cwd=self.script_dir,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                bufsize=1,
                env=env,
            )
            if process is None:
                return False

            while not self.stop_event.is_set():
                assert process.stdout is not None
                rlist, _, _ = select.select([process.stdout], [], [], 0.1)
                if self.stop_event.is_set():
                    self.process_runner.terminate_active()
                    break

                if rlist:
                    raw_line = process.stdout.readline()
                    if not raw_line:
                        break  # EOF Wait for wait()
                    if exec_results_file:
                        exec_results_file.write(raw_line)
                        exec_results_file.flush()
                    if run_output_file:
                        run_output_file.write(raw_line)
                        run_output_file.flush()
                    line = raw_line.strip()
                    if not line:
                        continue
                    parsed = self._parse_line_for_ui(line)
                    if parsed is not None:
                        self.queue.put(parsed)
                else:
                    now = time.time()
                    if log_buffer and now - last_log_time >= LOG_THROTTLE_SEC:
                        ts_short = time_utils.get_current_timestamp("[%H:%M:%S]")
                        summary = self._summarize_buffer(log_buffer)
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                        log_file.flush()
                        last_log_time = now
                    continue

                ts_short = time_utils.get_current_timestamp("[%H:%M:%S]")
                ts_full = time_utils.get_current_timestamp("[%Y-%m-%d %H:%M:%S]")
                now = time.time()

                if line.startswith("DATA|"):
                    parts = line.split("|")
                    if len(parts) >= 2:
                        event_type = parts[1]
                        if event_type == "COMP" and len(parts) >= 6:
                            # DATA|COMP|p|two_e|abundance|factors
                            csv_file.write(
                                f'{ts_full},{event_type},{parts[2]},{parts[3]},{parts[4]},"{parts[5]}"\n'
                            )
                        elif event_type == "PREFIX" and len(parts) >= 4:
                            # DATA|PREFIX|length|factors
                            csv_file.write(
                                f'{ts_full},{event_type},{parts[2]},,,"{parts[3]}"\n'
                            )
                    csv_file.flush()
                    continue

                # ── Structured trace routing ───────────────────────────
                # Route engine messages to the appropriate trace writer
                # instead of dumping raw output.
                json_event = (
                    parsed["event"]
                    if parsed and parsed.get("type") == "json_progress"
                    else None
                )
                json_event_name = (
                    json_event.get("event") if isinstance(json_event, dict) else None
                )

                if "=== UALBF Engine Initializing ===" in line:
                    self._trace_write_init_block(log_file, ts_full)
                    last_log_time = now

                elif line.startswith("Sieve:"):
                    # Sieve config line — store for Phase 1 box
                    sieve_diag["config"] = line
                    log_file.write(f"{ts_full} {line}\n")
                    log_file.flush()
                    last_log_time = now

                elif (
                    json_event is not None
                    and json_event_name == "phase"
                    and json_event.get("phase") == 1
                ) or line.startswith("PROGRESS|PHASE|1|"):
                    phase1_start_time = now
                    # Flush any pending buffer
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    self._trace_write_phase1_start(log_file, ts_full)
                    log_file.flush()
                    last_log_time = now

                elif line.startswith("Sieve|DIAG|"):
                    diag_text = line[len("Sieve|DIAG|") :]
                    if "Building trial sieve" in line:
                        sieve_diag["building"] = diag_text
                    elif "Trial sieve ready" in line:
                        sieve_diag["ready"] = diag_text
                    elif "Phase 1 complete" in line:
                        sieve_diag["complete"] = diag_text
                    log_file.write(f"{ts_full} {line}\n")
                    log_file.flush()
                    last_log_time = now

                elif line.startswith("Retained:"):
                    # Phase 1 results — write the sieve results box
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    phase1_elapsed = now - phase1_start_time if phase1_start_time else 0
                    self._trace_write_sieve_results(
                        log_file, ts_full, line, phase1_elapsed, sieve_diag
                    )
                    log_file.flush()
                    last_log_time = now

                elif (
                    json_event is not None
                    and json_event_name == "phase"
                    and json_event.get("phase") == 2
                ) or line.startswith("PROGRESS|PHASE|2|"):
                    phase2_start_time = now
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    self._trace_write_phase2_start(log_file, ts_full)
                    log_file.flush()
                    last_log_time = now

                elif json_event_name in (
                    "dfs_complete",
                    "d_f_s_complete",
                ) or line.startswith("DFS complete"):
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    phase2_elapsed = now - phase2_start_time if phase2_start_time else 0
                    dfs_trace_line = (
                        f"DFS complete. Evaluated Branches: {json_event.get('total_branches', 0)} | "
                        f"Abundance-pruned: {json_event.get('ap', 0)}"
                        if json_event
                        else line
                    )
                    self._trace_write_dfs_results(
                        log_file, ts_full, dfs_trace_line, phase2_elapsed
                    )
                    log_file.flush()
                    last_log_time = now

                elif (
                    json_event_name == "done"
                    or line.startswith("PROGRESS|DONE|")
                    or (
                        parsed
                        and parsed.get("type") == "json_progress"
                        and self._normalize_json_event(parsed.get("event"))[0] == "Done"
                    )
                ):
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    done_data = (
                        self._normalize_json_event(parsed.get("event"))[1]
                        if parsed and parsed.get("type") == "json_progress"
                        else {}
                    )
                    if done_data:
                        run_exhaustive = bool(
                            done_data.get("exhaustive", run_exhaustive)
                        )
                        run_sieve_limit = int(
                            done_data.get("sieve_limit", run_sieve_limit)
                        )
                        run_max_exponent = int(
                            done_data.get("max_exponent", run_max_exponent)
                        )
                    total_elapsed = now - run_start_time
                    phase1_dur = (
                        (phase2_start_time - phase1_start_time)
                        if (phase1_start_time and phase2_start_time)
                        else 0
                    )
                    phase2_dur = (now - phase2_start_time) if phase2_start_time else 0
                    self._trace_write_verification_result(
                        log_file,
                        ts_full,
                        line,
                        total_elapsed,
                        phase1_dur,
                        phase2_dur,
                        exhaustive=run_exhaustive,
                        sieve_limit=run_sieve_limit,
                        max_exponent=run_max_exponent,
                    )
                    log_file.flush()
                    last_log_time = now

                elif (
                    parsed
                    and parsed.get("type") == "json_progress"
                    and self._normalize_json_event(parsed.get("event"))[0]
                    == "SearchScope"
                ):
                    scope_data = self._normalize_json_event(parsed.get("event"))[1]
                    run_exhaustive = bool(scope_data.get("exhaustive", False))
                    run_sieve_limit = int(
                        scope_data.get("sieve_limit", run_sieve_limit)
                    )
                    run_max_exponent = int(
                        scope_data.get("max_exponent", run_max_exponent)
                    )
                    log_file.write(f"{ts_full} {line}\n")
                    log_file.flush()
                    last_log_time = now

                elif "QUASIPERFECT" in line:
                    log_file.write(f"\n{'█' * 80}\n")
                    log_file.write(f"{ts_full} ████ {line} ████\n")
                    log_file.write(f"{'█' * 80}\n\n")
                    log_file.flush()
                    last_log_time = now

                elif "Error" in line or "ERROR:" in line or "panic" in line.lower():
                    log_file.write(f"\n{ts_full} ✗ ERROR: {line}\n\n")
                    log_file.flush()
                    last_log_time = now

                elif json_event_name in (
                    "sieve_progress",
                    "status_update",
                ) or line.startswith("PROGRESS|UPDATE|"):
                    # Throttled batch logging for progress ticks
                    log_buffer.append(line)
                    if now - last_log_time >= LOG_THROTTLE_SEC:
                        summary = self._summarize_buffer(log_buffer)
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                        log_file.flush()
                        last_log_time = now

                else:
                    # Other unstructured output — batch with throttling
                    log_buffer.append(line)
                    if now - last_log_time >= LOG_THROTTLE_SEC:
                        if log_buffer:
                            summary = self._summarize_buffer(log_buffer)
                            log_file.write(f"{ts_short} [BATCH] {summary}\n")
                            log_buffer.clear()
                            log_file.flush()
                        last_log_time = now

            if self.stop_event.is_set():
                self.process_runner.terminate_active()
            else:
                process.wait()

            if log_buffer:
                summary = self._summarize_buffer(log_buffer)
                ts = time_utils.get_current_timestamp("[%H:%M:%S]")
                log_file.write(f"{ts} [BATCH] {summary}\n")

            if self.stop_event.is_set():
                return False

            self.last_engine_exit_code = process.returncode

            if process.returncode == 0:
                self.queue.put({"type": "success_exit"})
                log_file.write(
                    f"\n[{time_utils.get_current_timestamp('%H:%M:%S')}] ✓ Engine exited cleanly (code 0)\n"
                )
                return True
            elif process.returncode == 2:
                self.queue.put(
                    {"type": "config_error_exit", "code": str(process.returncode)}
                )
                total_elapsed = time.time() - run_start_time
                log_file.write(
                    f"\n[{time_utils.get_current_timestamp('%H:%M:%S')}] ✗ Engine configuration/CLI error (exit code {process.returncode})\n"
                )
                log_file.write(
                    f"           Total elapsed: {time_utils.format_hhmmss(total_elapsed)}\n"
                )
                log_file.write(
                    "           Check CLI arguments, environment variables, or signing configuration in run_output.log.\n\n"
                )
                return False
            elif process.returncode == 3:
                self.queue.put(
                    {"type": "manifest_error_exit", "code": str(process.returncode)}
                )
                total_elapsed = time.time() - run_start_time
                log_file.write(
                    f"\n[{time_utils.get_current_timestamp('%H:%M:%S')}] ✗ Engine proof manifest/verification error (exit code {process.returncode})\n"
                )
                log_file.write(
                    f"           Total elapsed: {time_utils.format_hhmmss(total_elapsed)}\n"
                )
                log_file.write(
                    "           Check proof_manifest.json and verification hashes in run_output.log.\n\n"
                )
                return False
            else:
                self.queue.put({"type": "crash_exit", "code": str(process.returncode)})
                total_elapsed = time.time() - run_start_time
                log_file.write(
                    f"\n[{time_utils.get_current_timestamp('%H:%M:%S')}] ✗ Engine CRASHED (exit code {process.returncode})\n"
                )
                log_file.write(
                    f"           Total elapsed: {time_utils.format_hhmmss(total_elapsed)}\n"
                )
                if self.args.debug:
                    log_file.write(
                        "           RUST_BACKTRACE=1 was set — check stderr for stack trace.\n\n"
                    )
                else:
                    log_file.write(
                        "           Re-run with --debug to enable RUST_BACKTRACE=1 for a stack trace.\n\n"
                    )
                return False

        except Exception as e:
            self.last_engine_exit_code = 1
            self.queue.put({"type": "error", "msg": str(e)})
            return False

        finally:
            if process is not None:
                if process.stdout is not None:
                    try:
                        process.stdout.close()
                    except Exception:
                        pass
                self.process_runner.clear(process)
            self.paused = False
            if log_file:
                try:
                    log_file.close()
                except Exception:
                    pass
            if csv_file:
                try:
                    csv_file.close()
                except Exception:
                    pass
            if exec_results_file:
                try:
                    exec_results_file.close()
                except Exception:
                    pass
            if run_output_file:
                try:
                    run_output_file.close()
                except Exception:
                    pass

    # Trace writers & telemetry parsing inherited from TraceWriterMixin / TelemetryMixin.

    def _log(self, text, level="info"):
        ts = time_utils.get_current_timestamp("%H:%M:%S")
        if getattr(self, "is_headless", False):
            # In headless mode, only print milestones and errors, filter out high-frequency info
            if level in ("phase", "success", "error", "qp"):
                print(f"[{ts}] {text}")
                sys.stdout.flush()
        self.log_lines.append((ts, text, level))
        if len(self.log_lines) > MAX_LOG_LINES:
            self.log_lines.pop(0)
            if not self.auto_follow:
                self.log_scroll_offset = max(0, self.log_scroll_offset - 1)

    # ═══════════════════════════════════════════════════════════════════
    #  Rendering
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
        max_offset = max(0, len(LEAN_THEOREMS) - visible_rows)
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
                return " Search complete. Press 'r' to raise bounds & re-run, 'q' to quit. "
            return f" Search complete (10^{_MAX_EXP} ceiling reached).  q=Quit "
        if state == RunState.FAILED_LEAN:
            if self.can_raise_bounds:
                return " Lean build failed. r=Retry same bounds  s=Skip & raise bounds  q=Quit "
            return " Lean build failed. r=Retry same bounds  q=Quit "
        if state == RunState.FAILED_ENGINE:
            if self.can_raise_bounds:
                return " Engine failed. r=Retry same bounds  s=Skip & raise bounds  q=Quit "
            return " Engine failed. r=Retry same bounds  q=Quit "
        if state == RunState.RUNNING_LEAN:
            return " Running Lean 4 build...  q=Quit  l=Lean "
        if self.paused:
            return " [PAUSED]  p=Resume  q=Quit  l=Lean  ↑/↓/j/k=Scroll "
        return " p=Pause  q=Quit  l=Lean  ↑/↓/j/k=Scroll "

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

            while not self.stop_event.is_set():
                self._process_queue()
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
                safe_addstr(
                    self.stdscr,
                    y_bar,
                    panel_x + 2,
                    "─── Bound History ───",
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
                self.log_lines[
                    self.log_scroll_offset : self.log_scroll_offset + max_visible
                ]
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

        total_theorems = len(LEAN_THEOREMS)
        visible_theorems = LEAN_THEOREMS[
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


# ═══════════════════════════════════════════════════════════════════════════════
#  Entry point
# ═══════════════════════════════════════════════════════════════════════════════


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
