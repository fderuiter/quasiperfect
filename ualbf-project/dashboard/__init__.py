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
from dashboard.log_filter import (
    IMPORTANT_LEVELS,
    LEVEL_PRESETS,
    filter_log_entries,
    find_match_spans,
    find_search_matches,
    format_log_entry,
    matches_level_preset,
    matches_log_entry,
    matches_query,
    next_level_preset,
    parse_query_terms,
    select_nearest_match,
    select_next_match,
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
    format_pruning_strip,
    safe_addstr,
)
from dashboard.scope_format import (
    format_done_scope_status,
    format_done_status,
    format_max_exponent_label,
    format_panel_scope_line,
    format_scope_caps,
    format_scope_notice,
    format_scope_summary,
    format_sieve_limit_label,
    format_trace_exponent_config,
    format_trace_phase1_loop,
    format_trace_sieve_config,
)
from dashboard.telemetry import TelemetryMixin
from dashboard.trace_writer import TraceWriterMixin

__all__: list[str] = []

# dashboard.cli
__all__ += [
    "_ENGINE_NAME",
    "__version__",
    "_load_engine_metadata",
    "get_dashboard_telemetry_interval",
    "parse_args",
    "validate_bounds_against_manifest",
    "validate_preflight",
]

# dashboard.config
__all__ += [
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
]

# dashboard.input_handler
__all__ += ["InputMixin"]

# dashboard.layout
__all__ += [
    "DashboardLayout",
    "FooterLayout",
    "LeanOverlayLayout",
    "LogPanelLayout",
    "MainPanelLayout",
    "compute_dashboard_layout",
    "compute_footer_layout",
    "compute_footer_text",
    "compute_lean_overlay_bounds",
]

# dashboard.lean_status
__all__ += ["LeanProofStatus"]

# dashboard.lifecycle
__all__ += [
    "ActionOutcome",
    "PipelineAction",
    "ProcessGroupRunner",
    "RunState",
    "SHUTDOWN_GRACE_SEC",
]

# dashboard.log_filter
__all__ += [
    "IMPORTANT_LEVELS",
    "LEVEL_PRESETS",
    "filter_log_entries",
    "find_match_spans",
    "find_search_matches",
    "format_log_entry",
    "matches_level_preset",
    "matches_log_entry",
    "matches_query",
    "next_level_preset",
    "parse_query_terms",
    "select_nearest_match",
    "select_next_match",
]

# dashboard.persistence
__all__ += ["MAX_BOUND_HISTORY", "PersistenceMixin"]

# dashboard.pipeline
__all__ += ["LOG_THROTTLE_SEC", "PipelineMixin"]

# dashboard.rendering
__all__ += [
    "COMPACT_HEADER_TEXT",
    "HEADER_ART",
    "LEAN_THEOREMS",
    "MAX_LOG_LINES",
    "REFRESH_HZ",
    "RenderMixin",
    "build_compact_header",
    "build_header_art",
    "format_pruning_strip",
    "safe_addstr",
]

# dashboard.scope_format
__all__ += [
    "format_done_scope_status",
    "format_done_status",
    "format_max_exponent_label",
    "format_panel_scope_line",
    "format_scope_caps",
    "format_scope_notice",
    "format_scope_summary",
    "format_sieve_limit_label",
    "format_trace_exponent_config",
    "format_trace_phase1_loop",
    "format_trace_sieve_config",
]

# dashboard.telemetry
__all__ += ["TelemetryMixin"]

# dashboard.trace_writer
__all__ += ["TraceWriterMixin"]
