"""Atomic bound history persistence and diagnostic snapshot export mixin."""

from __future__ import annotations

import collections
import contextlib
import json
import os
import tempfile
import time
from typing import TYPE_CHECKING, Any

from dashboard.lifecycle import RunState

MAX_BOUND_HISTORY = 100
TOAST_DURATION_SEC = 5.0


class PersistenceMixin:
    """Mixin providing atomic bound_history persistence and diagnostic snapshot export."""

    script_dir: str
    bound_history: list[tuple[int, int, str, float]]
    log_lines: collections.deque[tuple[str, str, str]] | list[tuple[str, str, str]]
    run_state: RunState
    current_run: int
    paused: bool
    phase_num: str
    phase_text: str
    status_text: str
    progress_pct: float
    processed_text: str
    rate_text: str
    eta_text: str
    qp_found: int
    last_run_success: bool | None
    last_engine_exit_code: int | None
    bound_min: int
    bound_max: int
    target_bound: str
    scope_sieve_limit: int
    scope_effective_sieve_limit: int | None
    scope_max_exponent: int
    search_exhaustive: bool
    search_scope_status: str
    abundance_pruned: int
    raycast_pruned: int
    boundary_pruned: int
    overflow_count: int
    retained_comps: str
    pruned_comps: str
    lean_initialized: bool
    toast_text: str
    toast_expires_at: float

    if TYPE_CHECKING:

        def _log(self, text: str, level: str = "info") -> None: ...
        def _enqueue_log(self, text: str, level: str = "info") -> None: ...

    def _bound_history_path(self) -> str:
        """Return the anchored path to logs/bound_history.json."""
        return os.path.join(self.script_dir, "logs", "bound_history.json")

    def _load_bound_history(self) -> list[tuple[int, int, str, float]]:
        """Load persisted bound history from logs/bound_history.json, recovering gracefully on errors."""
        history_path = self._bound_history_path()
        try:
            with open(history_path, encoding="utf-8") as f:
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
        tmp_path: str | None = None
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
                with contextlib.suppress(OSError):
                    os.unlink(tmp_path)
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

    def export_diagnostic_snapshot(self) -> str | None:
        """Atomically export current dashboard diagnostics to logs/dashboard_snapshot_<timestamp>.json."""
        logs_dir = os.path.join(self.script_dir, "logs")
        ts_slug = time.strftime("%Y%m%d_%H%M%S", time.localtime())
        snapshot_name = f"dashboard_snapshot_{ts_slug}.json"
        snapshot_path = os.path.join(logs_dir, snapshot_name)
        display_path = f"logs/{snapshot_name}"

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
                **(
                    {"effective_sieve_limit": effective_sieve}
                    if (
                        effective_sieve := getattr(
                            self, "scope_effective_sieve_limit", None
                        )
                    )
                    is not None
                    else {}
                ),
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

        tmp_path: str | None = None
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
            self.toast_text = f" ✓ Saved {display_path} "
            self.toast_expires_at = time.monotonic() + TOAST_DURATION_SEC
            self._log(f"💾 Saved {display_path}", "success")
            return snapshot_path
        except Exception as exc:
            if tmp_path and os.path.exists(tmp_path):
                with contextlib.suppress(OSError):
                    os.unlink(tmp_path)
            self.toast_text = f" ✗ Snapshot export failed: {exc} "
            self.toast_expires_at = time.monotonic() + TOAST_DURATION_SEC
            self._log(f"✗ Snapshot export failed: {exc}", "error")
            return None
