"""Modular dashboard components extracted from rust-engine/run_gui.py."""

from dashboard.config import (
    HAGIS_COHEN_LOWER_BOUND_EXP,
    MANIFEST_TARGET_MIN_EXP,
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
    PipelineAction,
    ProcessGroupRunner,
    RunState,
)
from dashboard.telemetry import TelemetryMixin
from dashboard.trace_writer import TraceWriterMixin

__all__ = [
    "HAGIS_COHEN_LOWER_BOUND_EXP",
    "MANIFEST_TARGET_MIN_EXP",
    "PHASE_ICONS",
    "RE_AB_PRUNED",
    "RE_DFS_COMPLETE",
    "RE_DFS_TRACE",
    "RE_P_ACTIVE",
    "RE_P_ACTIVE_TOTAL",
    "RE_PREFIXES",
    "RE_RETAINED_PRUNED",
    "RE_TARGET_BOUND",
    "VERIFIED_BASELINE",
    "VERIFIED_BASELINE_EXP",
    "LeanProofStatus",
    "SHUTDOWN_GRACE_SEC",
    "PipelineAction",
    "ProcessGroupRunner",
    "RunState",
    "TelemetryMixin",
    "TraceWriterMixin",
]
