"""Pipeline orchestration, engine subprocess execution, and lifecycle state."""

import contextlib
import os
import queue
import select
import signal
import subprocess
import threading
import time
from typing import TYPE_CHECKING, Any

import time_utils
from dashboard.config import _MAX_EXP
from dashboard.lifecycle import (
    SHUTDOWN_GRACE_SEC,
    ActionOutcome,
    PipelineAction,
    ProcessGroupRunner,
    RunState,
)
from dashboard.scope_format import (
    format_done_scope_status,
    format_scope_notice,
    format_scope_summary,
)

LOG_THROTTLE_SEC = 5.0  # minimum interval between log file writes
OUTPUT_FLUSH_INTERVAL_SEC = 0.25  # max interval between output file flushes
OUTPUT_FLUSH_BATCH_LINES = 256  # max lines buffered before flushing output files


class PipelineMixin:
    """Mixin coordinating RunState transitions, signals, actions, and subprocesses."""

    args: Any
    _state_lock: threading.Lock
    _run_state: RunState
    stop_event: threading.Event
    action_queue: "queue.Queue[PipelineAction]"
    queue: "queue.Queue[dict[str, Any]]"
    process_runner: ProcessGroupRunner
    _pipeline_thread: threading.Thread
    _prev_sigint_handler: Any
    _prev_sigterm_handler: Any
    _signals_installed: bool
    paused: bool
    status_text: str
    bound_min: int
    bound_max: int
    sieve_limit: int
    max_exponent: int
    prefix_stop: int
    checkpoint_path: str
    checkpoint_interval_sec: int
    no_resume: bool
    threads: int | None
    signing_key_path: str | None
    allow_ephemeral_signing_key: bool
    script_dir: str
    lean_project: str
    lean_status: Any
    skip_next_lean_build: bool
    current_run: int
    last_run_success: bool | None
    last_engine_exit_code: int | None
    bound_history: list[tuple[int, int, str, float]]
    verified_floor: str
    search_exhaustive: bool
    scope_sieve_limit: int
    scope_effective_sieve_limit: int | None
    scope_max_exponent: int
    scope_notice: str
    search_scope_status: str
    target_bound: str
    abundance_pruned: int
    raycast_pruned: int
    boundary_pruned: int
    overflow_count: int
    progress_pct: float
    processed_text: str
    throughput_hist: list[float]
    retained_comps: str
    pruned_comps: str

    if TYPE_CHECKING:

        def _log(self, text: str, level: str = "info") -> None: ...
        def _record_bound_history(
            self, bound_min: int, bound_max: int, result: str, elapsed: float
        ) -> None: ...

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
            self.skip_next_lean_build = False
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
            self.skip_next_lean_build = self.run_state == RunState.FAILED_LEAN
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

    def _run_pipeline(self) -> None:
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
                skip_lean = self.args.skip_lean_build or getattr(
                    self, "skip_next_lean_build", False
                )
                self.skip_next_lean_build = False
                if not skip_lean:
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
                    self._record_bound_history(
                        self.bound_min, self.bound_max, "⏹ Aborted", elapsed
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
                    self.search_scope_status = format_done_scope_status(
                        self.bound_min, self.bound_max, self.search_exhaustive
                    )
                elif (
                    self.stop_event.is_set() or self.run_state == RunState.SHUTTING_DOWN
                ):
                    result = "⏹ Aborted"
                else:
                    result = "✗ Failed"
                self._record_bound_history(
                    self.bound_min, self.bound_max, result, elapsed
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
    def _format_scope_notice(
        sieve_limit: int,
        max_exponent: int,
        exhaustive: bool,
        effective_sieve_limit: int | None = None,
    ) -> str:
        return format_scope_notice(
            sieve_limit, max_exponent, exhaustive, effective_sieve_limit
        )

    def _format_scope_summary(self) -> str:
        return format_scope_summary(
            self.scope_sieve_limit,
            self.scope_max_exponent,
            self.search_exhaustive,
            getattr(self, "scope_effective_sieve_limit", None),
        )

    def _reset_engine_stats(self) -> None:
        self.paused = False
        self.abundance_pruned = 0
        self.raycast_pruned = 0
        self.boundary_pruned = 0
        self.overflow_count = 0
        self.progress_pct = 0.0
        self.processed_text = "0"
        self.throughput_hist = []
        self.retained_comps = "—"
        self.pruned_comps = "—"
        self.search_exhaustive = False
        self.scope_sieve_limit = self.sieve_limit
        self.scope_effective_sieve_limit = None
        self.scope_max_exponent = self.max_exponent
        self.scope_notice = self._format_scope_notice(
            self.scope_sieve_limit,
            self.scope_max_exponent,
            self.search_exhaustive,
            self.scope_effective_sieve_limit,
        )
        self.search_scope_status = self._format_scope_summary()
        self.target_bound = f"10^{self.bound_min} < N < 10^{self.bound_max}"

    # ═══════════════════════════════════════════════════════════════════
    #  Engine subprocess + structured trace log writer
    # ═══════════════════════════════════════════════════════════════════

    def _run_engine(self, release: bool) -> bool:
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
        run_effective_sieve_limit: int | None = None
        run_max_exponent = self.max_exponent

        log_file = None
        csv_file = None
        exec_results_file = None
        run_output_file = None
        process: subprocess.Popen[Any] | None = None

        exec_results_dirty = False
        run_output_dirty = False
        csv_dirty = False
        dirty_output_lines = 0
        last_output_flush = time.time()

        def _flush_output_files(now_ts: float | None = None) -> None:
            nonlocal exec_results_dirty, run_output_dirty, csv_dirty
            nonlocal dirty_output_lines, last_output_flush
            if exec_results_dirty and exec_results_file is not None:
                exec_results_file.flush()
                exec_results_dirty = False
            if run_output_dirty and run_output_file is not None:
                run_output_file.flush()
                run_output_dirty = False
            if csv_dirty and csv_file is not None:
                csv_file.flush()
                csv_dirty = False
            dirty_output_lines = 0
            last_output_flush = time.time() if now_ts is None else now_ts

        try:
            if self.stop_event.is_set():
                return False

            env = os.environ.copy()
            passed_env: dict[str, str] = {
                "UALBF_TARGET_MIN_LOG10": str(self.bound_min),
                "UALBF_TARGET_MAX_LOG10": str(self.bound_max),
                "UALBF_SIEVE_LIMIT": str(self.sieve_limit),
                "UALBF_MAX_EXPONENT": str(self.max_exponent),
                "UALBF_PREFIX_STOP_THRESHOLD": str(self.prefix_stop),
                "UALBF_CHECKPOINT_PATH": str(self.checkpoint_path),
                "UALBF_CHECKPOINT_INTERVAL_SEC": str(self.checkpoint_interval_sec),
                "UALBF_NO_RESUME": "1" if self.no_resume else "0",
            }
            if self.threads is not None:
                passed_env["UALBF_THREADS"] = str(self.threads)
            if self.args.debug:
                passed_env["RUST_BACKTRACE"] = "1"
            else:
                env.pop("RUST_BACKTRACE", None)
            env.update(passed_env)

            # Check if we need to write the file header (first run ever)
            write_header = (
                not os.path.exists(log_path) or os.path.getsize(log_path) == 0
            )
            log_file = open(log_path, "a")  # noqa: SIM115

            if write_header:
                self._trace_write_file_header(log_file)  # type: ignore[attr-defined]

            self._trace_write_run_header(log_file, cmd, env=passed_env)  # type: ignore[attr-defined]
            log_file.flush()

            write_csv_header = (
                not os.path.exists(csv_path) or os.path.getsize(csv_path) == 0
            )
            csv_file = open(csv_path, "a")  # noqa: SIM115
            exec_results_file = open(exec_results_path, "a")  # noqa: SIM115
            run_output_file = open(run_output_path, "a")  # noqa: SIM115
            if write_csv_header:
                csv_file.write(
                    "timestamp,event_type,attribute1,attribute2,attribute3,factors\n"
                )
                csv_dirty = True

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
                        exec_results_dirty = True
                    if run_output_file:
                        run_output_file.write(raw_line)
                        run_output_dirty = True
                    dirty_output_lines += 1
                    line = raw_line.strip()
                    if not line:
                        now = time.time()
                        if (
                            dirty_output_lines >= OUTPUT_FLUSH_BATCH_LINES
                            or (now - last_output_flush) >= OUTPUT_FLUSH_INTERVAL_SEC
                        ):
                            _flush_output_files(now)
                        continue
                    parsed = self._parse_line_for_ui(line)  # type: ignore[attr-defined]
                    if parsed is not None:
                        self.queue.put(parsed)
                else:
                    now = time.time()
                    if exec_results_dirty or run_output_dirty or csv_dirty:
                        _flush_output_files(now)
                    if log_buffer and now - last_log_time >= LOG_THROTTLE_SEC:
                        ts_short = time_utils.get_current_timestamp("[%H:%M:%S]")
                        summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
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
                            csv_dirty = True
                        elif event_type == "PREFIX" and len(parts) >= 4:
                            # DATA|PREFIX|length|factors
                            csv_file.write(
                                f'{ts_full},{event_type},{parts[2]},,,"{parts[3]}"\n'
                            )
                            csv_dirty = True
                    if (
                        dirty_output_lines >= OUTPUT_FLUSH_BATCH_LINES
                        or (now - last_output_flush) >= OUTPUT_FLUSH_INTERVAL_SEC
                    ):
                        _flush_output_files(now)
                    continue

                if (
                    dirty_output_lines >= OUTPUT_FLUSH_BATCH_LINES
                    or (now - last_output_flush) >= OUTPUT_FLUSH_INTERVAL_SEC
                ):
                    _flush_output_files(now)

                # ── Structured trace routing ───────────────────────────
                json_event = (
                    parsed["event"]
                    if parsed and parsed.get("type") == "json_progress"
                    else None
                )
                json_event_name = (
                    json_event.get("event") if isinstance(json_event, dict) else None
                )
                norm_event_type, norm_event_data = (
                    self._normalize_json_event(json_event)  # type: ignore[attr-defined]
                    if json_event is not None
                    else (None, None)
                )

                if "=== UALBF Engine Initializing ===" in line:
                    self._trace_write_init_block(log_file, ts_full)  # type: ignore[attr-defined]
                    last_log_time = now

                elif line.startswith("Sieve:"):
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
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    self._trace_write_phase1_start(  # type: ignore[attr-defined]
                        log_file,
                        ts_full,
                        effective_sieve_limit=run_effective_sieve_limit,
                    )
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
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    phase1_elapsed = now - phase1_start_time if phase1_start_time else 0
                    self._trace_write_sieve_results(  # type: ignore[attr-defined]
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
                        summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    self._trace_write_phase2_start(log_file, ts_full)  # type: ignore[attr-defined]
                    log_file.flush()
                    last_log_time = now

                elif norm_event_type in (
                    "DFSComplete",
                    "TelemetrySummary",
                ) or line.startswith("DFS complete"):
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    phase2_elapsed = now - phase2_start_time if phase2_start_time else 0
                    if norm_event_type == "TelemetrySummary" and isinstance(
                        norm_event_data, dict
                    ):
                        total_branches = int(norm_event_data.get("total_branches", 0))
                        ab_pruned = int(norm_event_data.get("abundance_pruned", 0))
                        dfs_trace_line = (
                            f"DFS complete. Evaluated Branches: {total_branches} | "
                            f"Abundance-pruned: {ab_pruned}"
                        )
                        raycast_pruned: int | None = int(
                            norm_event_data.get("raycast_pruned", 0)
                        )
                        boundary_pruned: int | None = int(
                            norm_event_data.get("boundary_pruned", 0)
                        )
                    elif norm_event_type == "DFSComplete" and isinstance(
                        norm_event_data, dict
                    ):
                        dfs_trace_line = (
                            f"DFS complete. Evaluated Branches: {norm_event_data.get('total_branches', 0)} | "
                            f"Abundance-pruned: {norm_event_data.get('ap', 0)}"
                        )
                        raycast_pruned = int(norm_event_data.get("rp", 0))
                        boundary_pruned = int(norm_event_data.get("bp", 0))
                    else:
                        dfs_trace_line = line
                        raycast_pruned = None
                        boundary_pruned = None
                    self._trace_write_dfs_results(  # type: ignore[attr-defined]
                        log_file,
                        ts_full,
                        dfs_trace_line,
                        phase2_elapsed,
                        raycast_pruned=raycast_pruned,
                        boundary_pruned=boundary_pruned,
                    )
                    log_file.flush()
                    last_log_time = now

                elif (
                    json_event_name == "done"
                    or line.startswith("PROGRESS|DONE|")
                    or (
                        parsed
                        and parsed.get("type") == "json_progress"
                        and self._normalize_json_event(parsed.get("event"))[0] == "Done"  # type: ignore[attr-defined]
                    )
                ):
                    if log_buffer:
                        summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                    done_data = (
                        self._normalize_json_event(parsed.get("event"))[1]  # type: ignore[attr-defined]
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
                        if done_data.get("effective_sieve_limit") is not None:
                            run_effective_sieve_limit = int(
                                done_data["effective_sieve_limit"]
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
                    self._trace_write_verification_result(  # type: ignore[attr-defined]
                        log_file,
                        ts_full,
                        line,
                        total_elapsed,
                        phase1_dur,
                        phase2_dur,
                        exhaustive=run_exhaustive,
                        sieve_limit=run_sieve_limit,
                        max_exponent=run_max_exponent,
                        effective_sieve_limit=run_effective_sieve_limit,
                    )
                    log_file.flush()
                    last_log_time = now

                elif (
                    parsed
                    and parsed.get("type") == "json_progress"
                    and self._normalize_json_event(parsed.get("event"))[0]  # type: ignore[attr-defined]
                    == "SearchScope"
                ):
                    scope_data = self._normalize_json_event(parsed.get("event"))[1]  # type: ignore[attr-defined]
                    run_exhaustive = bool(scope_data.get("exhaustive", False))
                    run_sieve_limit = int(
                        scope_data.get("sieve_limit", run_sieve_limit)
                    )
                    if scope_data.get("effective_sieve_limit") is not None:
                        run_effective_sieve_limit = int(
                            scope_data["effective_sieve_limit"]
                        )
                    run_max_exponent = int(
                        scope_data.get("max_exponent", run_max_exponent)
                    )
                    log_file.write(f"{ts_full} {line}\n")
                    log_file.flush()
                    last_log_time = now

                elif norm_event_type == "Candidate" or "QUASIPERFECT" in line:
                    log_file.write(f"\n{'█' * 80}\n")
                    log_file.write(f"{ts_full} ████ {line} ████\n")
                    log_file.write(f"{'█' * 80}\n\n")
                    log_file.flush()
                    last_log_time = now

                elif (
                    norm_event_type in ("DFSInterrupted", "UnresolvedCandidate")
                    or "Error" in line
                    or "ERROR:" in line
                    or "panic" in line.lower()
                ):
                    log_file.write(f"\n{ts_full} ✗ ERROR: {line}\n\n")
                    log_file.flush()
                    last_log_time = now

                elif json_event_name in (
                    "sieve_progress",
                    "status_update",
                ) or line.startswith("PROGRESS|UPDATE|"):
                    log_buffer.append(line)
                    if now - last_log_time >= LOG_THROTTLE_SEC:
                        summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
                        log_file.write(f"{ts_short} [BATCH] {summary}\n")
                        log_buffer.clear()
                        log_file.flush()
                        last_log_time = now

                else:
                    log_buffer.append(line)
                    if now - last_log_time >= LOG_THROTTLE_SEC:
                        if log_buffer:
                            summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
                            log_file.write(f"{ts_short} [BATCH] {summary}\n")
                            log_buffer.clear()
                            log_file.flush()
                        last_log_time = now

            _flush_output_files()

            if self.stop_event.is_set():
                self.process_runner.terminate_active()
            else:
                process.wait()

            if log_buffer:
                summary = self._summarize_buffer(log_buffer)  # type: ignore[attr-defined]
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
                    with contextlib.suppress(Exception):
                        process.stdout.close()
                self.process_runner.clear(process)
            self.paused = False
            if log_file:
                with contextlib.suppress(Exception):
                    log_file.close()
            if csv_file:
                try:
                    if csv_dirty:
                        csv_file.flush()
                    csv_file.close()
                except Exception:
                    pass
            if exec_results_file:
                try:
                    if exec_results_dirty:
                        exec_results_file.flush()
                    exec_results_file.close()
                except Exception:
                    pass
            if run_output_file:
                try:
                    if run_output_dirty:
                        run_output_file.flush()
                    run_output_file.close()
                except Exception:
                    pass
