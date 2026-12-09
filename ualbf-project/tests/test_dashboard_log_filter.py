"""Pure unit tests for dashboard/log_filter.py search, live filter, and level helpers."""

import ast
from pathlib import Path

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


def test_log_filter_module_does_not_import_curses_or_re():
    """dashboard/log_filter.py must stay curses-free and regex-free (fixed-string only)."""
    mod_path = Path(__file__).parent.parent / "dashboard" / "log_filter.py"
    tree = ast.parse(mod_path.read_text(encoding="utf-8"))
    imported: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imported.add(node.module.split(".")[0])
    assert "curses" not in imported
    assert "re" not in imported


def test_level_preset_cycle_and_matching():
    """next_level_preset cycles all -> important -> error -> all and handles unknown presets."""
    assert LEVEL_PRESETS == ("all", "important", "error")
    assert next_level_preset("all") == "important"
    assert next_level_preset("important") == "error"
    assert next_level_preset("error") == "all"
    assert next_level_preset("unknown") == "all"

    for lvl in ("info", "phase", "success", "error", "qp"):
        assert matches_level_preset(lvl, "all") is True
        assert matches_level_preset(lvl, "unknown") is True

    assert matches_level_preset("info", "important") is False
    for lvl in IMPORTANT_LEVELS:
        assert matches_level_preset(lvl, "important") is True

    assert matches_level_preset("error", "error") is True
    assert matches_level_preset("phase", "error") is False
    assert matches_level_preset("info", "error") is False


def test_parse_query_terms_and_fixed_string_matching():
    """Queries split on '|', fold case, ignore empty terms, and treat regex chars literally."""
    assert parse_query_terms("") == ()
    assert parse_query_terms("|||") == ()
    assert parse_query_terms("Error|DFS|") == ("error", "dfs")
    assert parse_query_terms("Phase 2|sieve") == ("phase 2", "sieve")

    assert matches_query("anything", "") is True
    assert matches_query("anything", "|") is True
    assert matches_query("DFS complete", "error|dfs") is True
    assert matches_query("sieve progress", "error|dfs") is False

    # Fixed-string matching: regex metacharacters match literally, never as patterns
    assert matches_query("value = a.*b", "a.*b") is True
    assert matches_query("value = axxxb", "a.*b") is False
    assert matches_query("bucket [0-9]", "[0-9]") is True
    assert matches_query("bucket 5", "[0-9]") is False


def test_filter_log_entries_and_search_matches():
    """filter_log_entries and find_search_matches combine level presets and '|' queries."""
    entries = [
        ("12:00:01", "Sieve: p=3", "info"),
        ("12:00:02", "Started Phase 2: DFS", "phase"),
        ("12:00:03", "DFS complete: branches=10", "success"),
        ("12:00:04", "Engine CRASHED — error 101", "error"),
        ("12:00:05", "QUASIPERFECT NUMBER FOUND", "qp"),
    ]

    assert format_log_entry(entries[0]) == "[12:00:01] Sieve: p=3"
    assert matches_log_entry(entries[1], filter_query="DFS", level_preset="important")
    assert not matches_log_entry(
        entries[0], filter_query="Sieve", level_preset="important"
    )

    assert len(filter_log_entries(entries)) == 5
    important_only = filter_log_entries(entries, level_preset="important")
    assert [e[2] for e in important_only] == ["phase", "success", "error", "qp"]

    error_or_dfs = filter_log_entries(entries, filter_query="error|DFS")
    assert [e[1] for e in error_or_dfs] == [
        "Started Phase 2: DFS",
        "DFS complete: branches=10",
        "Engine CRASHED — error 101",
    ]

    assert find_search_matches(entries, "") == []
    assert find_search_matches(entries, "dfs|error") == [1, 2, 3]
    assert find_search_matches(entries, "12:00:05") == [4]


def test_find_match_spans_merges_overlapping_and_multiple_matches():
    """find_match_spans finds all case-insensitive spans and merges overlaps."""
    assert find_match_spans("hello", "") == []
    assert find_match_spans("", "hello") == []
    assert find_match_spans("abc", "xyz") == []

    # Repeated occurrences
    assert find_match_spans("DFS and dfs", "dfs") == [(0, 3), (8, 11)]

    # Overlapping terms merged into one span
    assert find_match_spans("abcdef", "abcd|cdef") == [(0, 6)]

    # Distinct terms sorted by start offset
    assert find_match_spans("[12:00:00] error in DFS", "dfs|error") == [
        (11, 16),
        (20, 23),
    ]


def test_select_nearest_and_next_match():
    """select_nearest_match prefers visible/closest match; select_next_match wraps cleanly."""
    assert select_nearest_match([], 0, 10) is None
    assert select_nearest_match([2, 8, 15], view_start=5, visible_rows=6) == 8
    assert select_nearest_match([1, 2, 20], view_start=5, visible_rows=4) == 2
    assert select_nearest_match([1, 11], view_start=5, visible_rows=4) == 11
    assert (
        select_nearest_match([6, 9], view_start=5, visible_rows=6, prefer_end=True) == 9
    )

    assert select_next_match([], None) is None
    assert select_next_match([1, 4, 9], None, backwards=False) == 1
    assert select_next_match([1, 4, 9], None, backwards=True) == 9
    assert select_next_match([1, 4, 9], 1, backwards=False) == 4
    assert select_next_match([1, 4, 9], 9, backwards=False) == 1
    assert select_next_match([1, 4, 9], 4, backwards=True) == 1
    assert select_next_match([1, 4, 9], 1, backwards=True) == 9
