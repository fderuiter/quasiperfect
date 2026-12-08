"""Run state machine and POSIX process-group lifecycle management."""

from enum import Enum
import os
import signal
import subprocess
import threading
import time
from typing import Any, Optional

SHUTDOWN_GRACE_SEC = 3.0


class RunState(Enum):
    """Explicit lifecycle state for the dashboard pipeline."""

    RUNNING_LEAN = "running_lean"
    RUNNING_ENGINE = "running_engine"
    COMPLETED = "completed"
    FAILED_LEAN = "failed_lean"
    FAILED_ENGINE = "failed_engine"
    SHUTTING_DOWN = "shutting_down"


class PipelineAction(Enum):
    """Thread-safe commands sent from the UI loop to the pipeline worker."""

    RETRY = "retry"
    RAISE_AND_RERUN = "raise_and_rerun"
    QUIT = "quit"


class ActionOutcome(Enum):
    """Tri-state outcome returned by applying a post-run pipeline action."""

    RERUN = "rerun"
    STAY_IDLE = "stay_idle"
    EXIT = "exit"


class ProcessGroupRunner:
    """Launch and tear down child subprocesses in isolated POSIX process groups."""

    def __init__(self, stop_event: Optional[threading.Event] = None):
        self._lock = threading.Lock()
        self._stop_event = stop_event
        self._active_proc: Optional[subprocess.Popen[Any]] = None
        self._active_pgid: Optional[int] = None
        self._paused: bool = False

    @property
    def active_process(self) -> Optional[subprocess.Popen[Any]]:
        with self._lock:
            return self._active_proc

    @property
    def paused(self) -> bool:
        with self._lock:
            return self._paused

    def start(
        self, cmd: list[str], **popen_kwargs: Any
    ) -> Optional[subprocess.Popen[Any]]:
        """Spawn *cmd* in its own POSIX session/process group and track it."""
        popen_kwargs["start_new_session"] = True
        with self._lock:
            if self._stop_event is not None and self._stop_event.is_set():
                return None
            proc = subprocess.Popen(cmd, **popen_kwargs)
            self._active_proc = proc
            self._paused = False
            try:
                self._active_pgid = os.getpgid(proc.pid)
            except (ProcessLookupError, PermissionError, OSError):
                self._active_pgid = proc.pid
            return proc

    def clear(self, proc: Optional[subprocess.Popen[Any]] = None) -> None:
        """Stop tracking *proc* (or whatever is active if *proc* is None)."""
        with self._lock:
            if proc is None or self._active_proc is proc:
                self._active_proc = None
                self._active_pgid = None
                self._paused = False

    def pause_active(self) -> bool:
        """Send SIGSTOP to the active process group. Return True if paused."""
        if not hasattr(signal, "SIGSTOP"):
            return False
        with self._lock:
            proc = self._active_proc
            pgid = self._active_pgid
            if proc is None or pgid is None or proc.poll() is not None or self._paused:
                return False
            if self._send_pgid_signal(pgid, signal.SIGSTOP):
                self._paused = True
                return True
            return False

    def resume_active(self) -> bool:
        """Send SIGCONT to the active process group. Return True if resumed."""
        if not hasattr(signal, "SIGCONT"):
            return False
        with self._lock:
            proc = self._active_proc
            pgid = self._active_pgid
            self._paused = False
            if proc is None or pgid is None:
                return False
            return self._send_pgid_signal(pgid, signal.SIGCONT)

    @staticmethod
    def _send_pgid_signal(pgid: int, sig: int) -> bool:
        """Send *sig* to process group *pgid*. Return False if group no longer exists."""
        try:
            os.killpg(pgid, sig)
            return True
        except ProcessLookupError:
            return False
        except PermissionError:
            return False
        except OSError:
            return False

    @staticmethod
    def _group_alive(pgid: int) -> bool:
        """Return True if at least one process in *pgid* still exists."""
        try:
            os.killpg(pgid, 0)
            return True
        except ProcessLookupError:
            return False
        except PermissionError:
            return True
        except OSError:
            return False

    def terminate_active(self, grace_seconds: float = SHUTDOWN_GRACE_SEC) -> None:
        """Send SIGTERM to the active process group, escalating to SIGKILL after *grace_seconds*."""
        with self._lock:
            proc = self._active_proc
            pgid = self._active_pgid
            was_paused = self._paused
            self._paused = False

        if proc is None or pgid is None:
            return

        if was_paused and hasattr(signal, "SIGCONT"):
            self._send_pgid_signal(pgid, signal.SIGCONT)

        self._send_pgid_signal(pgid, signal.SIGTERM)

        deadline = time.monotonic() + max(0.0, grace_seconds)
        while time.monotonic() < deadline:
            proc.poll()
            if proc.returncode is not None and not self._group_alive(pgid):
                self.clear(proc)
                return
            time.sleep(0.05)

        proc.poll()
        if proc.returncode is None or self._group_alive(pgid):
            self._send_pgid_signal(pgid, signal.SIGKILL)
            try:
                proc.wait(timeout=1.0)
            except subprocess.TimeoutExpired:
                pass

        self.clear(proc)
