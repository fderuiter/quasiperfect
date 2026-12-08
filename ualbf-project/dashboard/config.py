"""Shared constants, manifest defaults, and regexes for the UALBF dashboard."""

import json
import os
import re

PHASE_ICONS = {
    "0": "📐",  # Lean Build
    "1": "⚗ ",  # Sieve
    "2": "🌳",  # DFS + Ray-Cast (fused)
}

MAX_THROUGHPUT_HIST = 200  # cap sparkline history to bound memory on long runs

# Literature baseline: Hagis & Cohen (1982) proved any QPN satisfies N > 10^35.
HAGIS_COHEN_LOWER_BOUND_EXP = 35

# Default search parameters loaded from bounds_manifest.json (not a proven non-existence bound).
_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
try:
    with open(
        os.path.join(_PROJECT_ROOT, "bounds_manifest.json"),
        "r",
        encoding="utf-8",
    ) as _f:
        _bounds_manifest = json.load(_f)
    MANIFEST_TARGET_MIN_EXP = _bounds_manifest["search_bounds"]["target_min_log10"][
        "value"
    ]
    _MAX_EXP = _bounds_manifest["search_bounds"]["target_max_log10"]["value"]
    _SIEVE_LIMIT = _bounds_manifest["search_bounds"]["sieve_limit"]["value"]
    _MAX_EXPONENT = _bounds_manifest["search_bounds"]["max_exponent"]["value"]
    _PREFIX_STOP = _bounds_manifest["search_bounds"]["prefix_stop_threshold"]["value"]
except Exception:
    MANIFEST_TARGET_MIN_EXP = 37
    _MAX_EXP = 43
    _SIEVE_LIMIT = 250000
    _MAX_EXPONENT = 4
    _PREFIX_STOP = 100000000000

# Backward-compatible aliases for CLI default tests and callers
VERIFIED_BASELINE_EXP = MANIFEST_TARGET_MIN_EXP
VERIFIED_BASELINE = f"10^{HAGIS_COHEN_LOWER_BOUND_EXP} (Hagis & Cohen 1982)"

# Compiled regular expressions for high-frequency logs parsing
RE_TARGET_BOUND = re.compile(r"Target Bound:\s*10\^(\d+)\s*<\s*N\s*<\s*10\^(\d+)")
RE_RETAINED_PRUNED = re.compile(r"Retained:\s*([\d,]+),\s*Pruned:\s*([\d,]+)")
RE_DFS_COMPLETE = re.compile(
    r"DFS complete\.\s*Abundance-pruned:\s*(\d+)\s*\|\s*Topological-pruned:\s*(\d+)\s*\|\s*Conflicts learned:\s*(\d+)"
)
RE_DFS_TRACE = re.compile(
    r"DFS complete\.\s*Evaluated Branches:\s*(\d+)\s*\|\s*Abundance-pruned:\s*(\d+)"
)
RE_P_ACTIVE = re.compile(r"P-Active:\s*(.+?)\s*\|")
RE_P_ACTIVE_TOTAL = re.compile(r"\((\d+)\s*total\)")
RE_AB_PRUNED = re.compile(r"AbPruned:\s*([\d,]+)")
RE_PREFIXES = re.compile(r"Prefixes:\s*([\d,]+)")
