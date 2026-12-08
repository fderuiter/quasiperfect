"""Modular dashboard components extracted from rust-engine/run_gui.py."""

from dashboard.cli import (
    _ENGINE_NAME,
    __version__,
    _load_engine_metadata,
    get_dashboard_telemetry_interval,
    parse_args,
    validate_bounds_against_manifest,
    validate_preflight,
)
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
from dashboard.input_handler import InputMixin
from dashboard.layout import (
    DashboardLayout,
    FooterLayout,
    LeanOverlayLayout,
    LogPanelLayout,
    MainPanelLayout,
    compute_dashboard_layout,
    compute_footer_layout,
    compute_footer_text,
    compute_lean_overlay_bounds,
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
    HEADER_ART,
    LEAN_THEOREMS,
    MAX_LOG_LINES,
    REFRESH_HZ,
    RenderMixin,
    safe_addstr,
)
from dashboard.telemetry import TelemetryMixin
from dashboard.trace_writer import TraceWriterMixin

__all__ = [
    "ActionOutcome",
    "DashboardLayout",
    "FooterLayout",
    "HAGIS_COHEN_LOWER_BOUND_EXP",
    "HEADER_ART",
    "InputMixin",
    "LEAN_THEOREMS",
    "LOG_THROTTLE_SEC",
    "LeanOverlayLayout",
    "LeanProofStatus",
    "LogPanelLayout",
    "MANIFEST_TARGET_MIN_EXP",
    "MAX_BOUND_HISTORY",
    "MAX_LOG_LINES",
    "MainPanelLayout",
    "PHASE_ICONS",
    "PersistenceMixin",
    "PipelineAction",
    "PipelineMixin",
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
    "RenderMixin",
    "RunState",
    "SHUTDOWN_GRACE_SEC",
    "TelemetryMixin",
    "TraceWriterMixin",
    "VERIFIED_BASELINE",
    "VERIFIED_BASELINE_EXP",
    "_ENGINE_NAME",
    "__version__",
    "_load_engine_metadata",
    "compute_dashboard_layout",
    "compute_footer_layout",
    "compute_footer_text",
    "compute_lean_overlay_bounds",
    "get_dashboard_telemetry_interval",
    "parse_args",
    "safe_addstr",
    "validate_bounds_against_manifest",
    "validate_preflight",
]
