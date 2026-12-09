"""Pure, curses-independent log search, live filter, and level preset helpers."""

from __future__ import annotations

from collections.abc import Iterable, Sequence

LogEntry = tuple[str, str, str]

LEVEL_PRESETS: tuple[str, ...] = ("all", "important", "error")
IMPORTANT_LEVELS: frozenset[str] = frozenset({"phase", "success", "error", "qp"})


def next_level_preset(current: str) -> str:
    """Return the next level filter preset in the cycle: all -> important -> error -> all."""
    try:
        idx = LEVEL_PRESETS.index(current)
    except ValueError:
        return LEVEL_PRESETS[0]
    return LEVEL_PRESETS[(idx + 1) % len(LEVEL_PRESETS)]


def parse_query_terms(query: str) -> tuple[str, ...]:
    """Split a '|'-delimited fixed-string query into case-folded non-empty terms."""
    if not query:
        return ()
    return tuple(part.lower() for part in query.split("|") if part)


def matches_level_preset(level: str, preset: str) -> bool:
    """Return True if a log entry level passes the active level filter preset."""
    if preset == "all":
        return True
    if preset == "important":
        return level in IMPORTANT_LEVELS
    if preset == "error":
        return level == "error"
    return True


def format_log_entry(entry: LogEntry) -> str:
    """Format a (timestamp, text, level) log tuple as displayed in the Event Stream."""
    ts, text, _ = entry
    return f"[{ts}] {text}"


def matches_query(text: str, query: str) -> bool:
    """Return True if text contains any '|'-delimited case-insensitive fixed-string term."""
    terms = parse_query_terms(query)
    if not terms:
        return True
    lowered = text.lower()
    return any(term in lowered for term in terms)


def matches_log_entry(
    entry: LogEntry,
    *,
    filter_query: str = "",
    level_preset: str = "all",
) -> bool:
    """Return True if a (timestamp, text, level) tuple passes level and text filters."""
    if not matches_level_preset(entry[2], level_preset):
        return False
    return matches_query(format_log_entry(entry), filter_query)


def filter_log_entries(
    entries: Iterable[LogEntry],
    *,
    filter_query: str = "",
    level_preset: str = "all",
) -> list[LogEntry]:
    """Filter log_lines tuples by level preset and case-insensitive '|'-separated terms."""
    terms = parse_query_terms(filter_query)
    if level_preset == "all" and not terms:
        return list(entries)
    result: list[LogEntry] = []
    for entry in entries:
        if not matches_level_preset(entry[2], level_preset):
            continue
        if terms:
            lowered = format_log_entry(entry).lower()
            if not any(term in lowered for term in terms):
                continue
        result.append(entry)
    return result


def find_search_matches(entries: Sequence[LogEntry], search_query: str) -> list[int]:
    """Return 0-based indices of entries matching any fixed-string term in search_query."""
    terms = parse_query_terms(search_query)
    if not terms:
        return []
    matches: list[int] = []
    for idx, entry in enumerate(entries):
        lowered = format_log_entry(entry).lower()
        if any(term in lowered for term in terms):
            matches.append(idx)
    return matches


def find_match_spans(text: str, query: str) -> list[tuple[int, int]]:
    """Return sorted, merged non-overlapping (start, end) match spans in text."""
    terms = parse_query_terms(query)
    if not terms or not text:
        return []
    lowered = text.lower()
    raw_spans: list[tuple[int, int]] = []
    for term in terms:
        term_len = len(term)
        pos = lowered.find(term, 0)
        while pos != -1:
            raw_spans.append((pos, pos + term_len))
            pos = lowered.find(term, pos + term_len)
    if not raw_spans:
        return []
    raw_spans.sort()
    merged: list[tuple[int, int]] = [raw_spans[0]]
    for start, end in raw_spans[1:]:
        prev_start, prev_end = merged[-1]
        if start <= prev_end:
            merged[-1] = (prev_start, max(prev_end, end))
        else:
            merged.append((start, end))
    return merged


def select_nearest_match(
    match_indices: Sequence[int],
    view_start: int,
    visible_rows: int,
    *,
    prefer_end: bool = False,
) -> int | None:
    """Select the match closest to the current viewport [view_start, view_end]."""
    if not match_indices:
        return None
    view_end = view_start + max(1, visible_rows) - 1
    anchor = view_end if prefer_end else view_start

    def _key(idx: int) -> tuple[int, int, int]:
        if view_start <= idx <= view_end:
            dist = 0
        elif idx < view_start:
            dist = view_start - idx
        else:
            dist = idx - view_end
        return (dist, abs(idx - anchor), -idx if prefer_end else idx)

    return min(match_indices, key=_key)


def select_next_match(
    match_indices: Sequence[int],
    current_index: int | None,
    *,
    backwards: bool = False,
) -> int | None:
    """Return the next (or previous) match index with wrap-around."""
    if not match_indices:
        return None
    if current_index is None:
        return match_indices[-1] if backwards else match_indices[0]
    if backwards:
        for idx in reversed(match_indices):
            if idx < current_index:
                return idx
        return match_indices[-1]
    for idx in match_indices:
        if idx > current_index:
            return idx
    return match_indices[0]
