"""
Unit tests for engine scope metadata, honest terminal dashboard copy, and trace log output.
"""

import json
import sys
from pathlib import Path

import pytest
import run_gui

from dashboard import scope_format

rust_engine_dir = Path(__file__).parent.parent / "rust-engine"


@pytest.fixture(autouse=True)
def _isolate_dashboard_script_dir(monkeypatch, tmp_path):
    """Isolate run_gui._SCRIPT_DIR so persisted logs/bound_history.json never leaks between tests."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))


def test_header_art_banner_copy():
    """HEADER_ART must show configured target interval and non-exhaustive status with no false claims."""
    banner = "\n".join(run_gui.HEADER_ART)
    assert f"10^{run_gui.MANIFEST_TARGET_MIN_EXP} < N < 10^{run_gui._MAX_EXP}" in banner
    assert "Non-Exhaustive" in banner
    assert "No QPN exists below" not in banner
    assert "Established:" not in banner


def test_parse_snake_case_tagged_json_events():
    """_parse_line_for_ui must parse snake_case internally-tagged SearchEvent JSON from events.rs."""
    scope_line = json.dumps(
        {
            "event": "search_scope",
            "target_min_log10": 37,
            "target_max_log10": 43,
            "sieve_limit": 250000,
            "max_exponent": 4,
            "exhaustive": False,
        }
    )
    res_scope = run_gui.CursesGUI._parse_line_for_ui(None, scope_line)
    assert res_scope is not None
    assert res_scope["type"] == "json_progress"
    assert res_scope["event"]["event"] == "search_scope"

    phase_line = json.dumps(
        {"event": "phase", "phase": 1, "name": "Legendre-Cattaneo Sieve"}
    )
    res_phase = run_gui.CursesGUI._parse_line_for_ui(None, phase_line)
    assert res_phase is not None
    assert res_phase["type"] == "json_progress"
    assert res_phase["event"]["event"] == "phase"

    status_line = json.dumps(
        {
            "event": "status_update",
            "c": 10,
            "total_weight_scaled": 100,
            "comp": 25,
            "pr": 1,
            "active_str": "3, 5",
            "prefixes": 4,
            "ap": 2,
        }
    )
    res_status = run_gui.CursesGUI._parse_line_for_ui(None, status_line)
    assert res_status is not None
    assert res_status["type"] == "json_progress"
    assert res_status["event"]["event"] == "status_update"

    dfs_line = json.dumps(
        {
            "event": "d_f_s_complete",
            "total_branches": 500,
            "ap": 100,
            "rp": 10,
            "bp": 5,
            "math_interruptions": 0,
        }
    )
    res_dfs = run_gui.CursesGUI._parse_line_for_ui(None, dfs_line)
    assert res_dfs is not None
    assert res_dfs["type"] == "json_progress"
    assert res_dfs["event"]["event"] == "d_f_s_complete"

    done_line = json.dumps(
        {
            "event": "done",
            "target_min_log10": 37,
            "target_max_log10": 43,
            "elapsed_ms": 4200,
            "exhaustive": False,
            "sieve_limit": 250000,
            "max_exponent": 4,
        }
    )
    res_done = run_gui.CursesGUI._parse_line_for_ui(None, done_line)
    assert res_done is not None
    assert res_done["type"] == "json_progress"
    assert res_done["event"]["event"] == "done"


def test_non_exhaustive_done_and_scope_handling(monkeypatch, tmp_path):
    """Non-exhaustive SearchScope and Done events must never render proof/confirmation claims."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--min", "37", "--max", "43"]
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())
    gui.script_dir = str(tmp_path)

    long_notice = (
        "Search scope: only N whose prime powers p^(2e) have p < 250000 and e <= 4. "
        "This run is NOT an exhaustive search of the target interval."
    )
    assert len(long_notice) > 120

    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "search_scope",
                "target_min_log10": 37,
                "target_max_log10": 43,
                "sieve_limit": 250000,
                "max_exponent": 4,
                "exhaustive": False,
            },
        }
    )
    gui.queue.put({"type": "unstructured", "line": long_notice})
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "done",
                "target_min_log10": 37,
                "target_max_log10": 43,
                "elapsed_ms": 987,
                "exhaustive": False,
                "sieve_limit": 250000,
                "max_exponent": 4,
            },
        }
    )
    gui._process_queue()

    assert gui.search_exhaustive is False
    assert gui.scope_sieve_limit == 250000
    assert gui.scope_max_exponent == 4
    assert gui.phase_text == "✓ Phase 4: Search Complete (Non-Exhaustive)"
    assert "No QPN found in bounded scope" in gui.status_text
    assert "Verification Complete" not in gui.phase_text
    assert "Confirmed" not in gui.status_text
    assert "Verified <=" not in gui.search_scope_status
    assert "Verified ≤" not in gui.search_scope_status
    assert "non-exhaustive" in gui.search_scope_status

    # Verify full non-exhaustiveness notice was NOT truncated at 120 chars
    logged_texts = [text for _, text, _ in gui.log_lines]
    assert long_notice in logged_texts

    # Verify telemetry export includes exhaustive flag and scope limits
    gui._export_telemetry()
    telemetry_data = json.loads(
        (tmp_path / "telemetry.json").read_text(encoding="utf-8")
    )
    assert telemetry_data["exhaustive"] is False
    assert telemetry_data["sieve_limit"] == 250000
    assert telemetry_data["max_exponent"] == 4
    assert telemetry_data["search_scope"] == {
        "sieve_limit": 250000,
        "max_exponent": 4,
        "exhaustive": False,
    }


def test_exhaustive_done_event_renders_verification_complete(monkeypatch, tmp_path):
    """Only an explicit exhaustive=True Done event may render verification-complete language."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--min", "37", "--max", "43"]
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())

    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "done",
                "target_min_log10": 37,
                "target_max_log10": 43,
                "elapsed_ms": 500,
                "exhaustive": True,
                "sieve_limit": 250000,
                "max_exponent": 4,
            },
        }
    )
    gui._process_queue()

    assert gui.search_exhaustive is True
    assert gui.phase_text == "✓ Phase 4: Verification Complete"
    assert "Confirmed" in gui.status_text
    assert "(exhaustive)" in gui.search_scope_status


def test_trace_log_header_and_non_exhaustive_summary(monkeypatch, tmp_path):
    """Trace log must cite Hagis & Cohen (1982) as 10^35 and never claim non-existence on bounded runs."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--min", "37", "--max", "43"]
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())

    trace_path = tmp_path / "engine_trace.log"
    done_json = json.dumps(
        {
            "event": "done",
            "target_min_log10": 37,
            "target_max_log10": 43,
            "elapsed_ms": 1200,
            "exhaustive": False,
            "sieve_limit": 250000,
            "max_exponent": 4,
        }
    )
    with open(trace_path, "w", encoding="utf-8") as f:
        gui._trace_write_file_header(f)
        gui._trace_write_verification_result(
            f,
            "[2026-01-01 00:00:00]",
            done_json,
            total_elapsed=1.2,
            phase1_dur=0.2,
            phase2_dur=1.0,
        )

    content = trace_path.read_text(encoding="utf-8")
    assert "Prototype Search Engine" in content
    assert "Hagis & Cohen (1982) proved any QPN satisfies N > 10^35" in content
    assert f"target_min_log10 = 10^{run_gui.MANIFEST_TARGET_MIN_EXP}" in content
    assert "Hagis & Cohen (1982) proved N > 10^35" in content
    assert "No quasiperfect number was found within the bounded search scope" in content
    assert "establishes no new lower bound on N" in content
    assert "No quasiperfect number exists below 10^43" not in content
    assert "No QPN exists below 10^37" not in content
    assert "N ≤ 10^37" not in content


def test_render_dashboard_uses_search_scope_and_no_false_claims(monkeypatch, tmp_path):
    """Rendering CursesGUI panel must display Search Scope and active caps without Verified <= claims."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    class FakeScreen:
        def __init__(self, h=40, w=120):
            self.h = h
            self.w = w
            self.writes = []

        def getmaxyx(self):
            return (self.h, self.w)

        def erase(self):
            self.writes.clear()

        def addstr(self, y, x, text, attr=0):
            self.writes.append(text)

        def refresh(self):
            pass

    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--min", "37", "--max", "43"]
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())
    gui.stdscr = FakeScreen()
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "done",
                "target_min_log10": 37,
                "target_max_log10": 43,
                "elapsed_ms": 250,
                "exhaustive": False,
                "sieve_limit": 250000,
                "max_exponent": 4,
            },
        }
    )
    gui._process_queue()
    gui._render()

    rendered = "\n".join(gui.stdscr.writes)
    assert "Search Scope" in rendered
    assert "p < 250000, e <= 4" in rendered
    assert "Non-Exhaustive" in rendered
    assert "Verified ≤" not in rendered
    assert "Verified <=" not in rendered
    assert "Verification Complete" not in rendered
    assert "Confirmed" not in rendered
    assert "No QPN exists below" not in rendered


def test_dfs_complete_pruning_metrics_telemetry_render_and_reset(monkeypatch, tmp_path):
    """DFSComplete must track ap/rp/bp, export pruning in telemetry.json, render all three, and reset cleanly."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    class FakeScreen:
        def __init__(self, h=24, w=70):
            self.h = h
            self.w = w
            self.writes = []

        def getmaxyx(self):
            return (self.h, self.w)

        def erase(self):
            self.writes.clear()

        def addstr(self, y, x, text, attr=0):
            self.writes.append(text)

        def refresh(self):
            pass

    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--min", "37", "--max", "43"]
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())
    gui.script_dir = str(tmp_path)

    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "dfs_complete",
                "total_branches": 12345,
                "ap": 456,
                "rp": 78,
                "bp": 9,
                "math_interruptions": 0,
            },
        }
    )
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {"event": "overflow", "p": "17", "pow": 4},
        }
    )
    gui._process_queue()

    assert gui.abundance_pruned == 456
    assert gui.raycast_pruned == 78
    assert gui.boundary_pruned == 9
    assert gui.overflow_count == 1
    assert "RaycastPruned: 78" in gui.status_text
    assert "BoundaryPruned: 9" in gui.status_text
    assert any(
        "raycast_pruned=78" in text and "boundary_pruned=9" in text
        for _, text, _ in gui.log_lines
    )

    # Export telemetry atomically and verify pruning object + existing top-level keys
    gui._export_telemetry()
    telemetry_path = tmp_path / "telemetry.json"
    telemetry_data = json.loads(telemetry_path.read_text(encoding="utf-8"))
    assert telemetry_data["pruning"] == {
        "abundance_pruned": 456,
        "raycast_pruned": 78,
        "boundary_pruned": 9,
        "overflow_count": 1,
    }
    assert "candidate_rate" in telemetry_data
    assert "search_scope" in telemetry_data
    assert "lean_statuses" in telemetry_data
    # No leftover temp files
    assert not list(tmp_path.glob(".telemetry.*.tmp"))

    # Wide terminal renders all three pruning counts
    gui.stdscr = FakeScreen(h=40, w=120)
    gui._render()
    wide_rendered = "\n".join(gui.stdscr.writes)
    assert "AbundancePrune: 456" in wide_rendered
    assert "RaycastPrune: 78" in wide_rendered
    assert "BoundaryPrune: 9" in wide_rendered

    # Narrow 70x24 terminal clips safely without crashing
    gui.stdscr = FakeScreen(h=24, w=70)
    gui._render()
    assert any("AbundancePrune: 456" in line for line in gui.stdscr.writes)

    # _reset_engine_stats clears all pruning counters
    gui._reset_engine_stats()
    assert gui.abundance_pruned == 0
    assert gui.raycast_pruned == 0
    assert gui.boundary_pruned == 0
    assert gui.overflow_count == 0


def test_trace_write_dfs_results_records_raycast_and_boundary_pruning(
    monkeypatch, tmp_path
):
    """_trace_write_dfs_results must write real raycast_pruned and boundary_pruned counts."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--min", "37", "--max", "43"]
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())

    trace_path = tmp_path / "dfs_trace.log"
    with open(trace_path, "w", encoding="utf-8") as f:
        gui._trace_write_dfs_results(
            f,
            "[2026-01-01 00:00:00]",
            "DFS complete. Evaluated Branches: 9001 | Abundance-pruned: 321",
            elapsed_sec=12.0,
            raycast_pruned=44,
            boundary_pruned=17,
        )

    content = trace_path.read_text(encoding="utf-8")
    assert "Evaluated Branches:" in content and "9001" in content
    assert "Abundance-pruned:" in content and "321" in content
    assert "Ray-cast rejections:" in content and "44" in content
    assert "Boundary-pruned:" in content and "17" in content


def test_scope_formatter_zero_sentinels_and_mixed_caps():
    """Shared scope formatter must translate 0 sentinels into dynamic labels and never emit p < 0 / e <= 0."""
    assert scope_format.format_sieve_limit_label(0) == "dynamic"
    assert (
        scope_format.format_sieve_limit_label(0, effective_sieve_limit=316227)
        == "dynamic (p < 316227)"
    )
    assert (
        scope_format.format_sieve_limit_label(
            0, effective_sieve_limit=316227, comma_sep=True
        )
        == "dynamic (p < 316,227)"
    )
    assert scope_format.format_sieve_limit_label(250000) == "p < 250000"
    assert scope_format.format_max_exponent_label(0) == "dynamic"
    assert scope_format.format_max_exponent_label(4) == "e <= 4"

    # Both zero, without and with effective sieve limit
    assert scope_format.format_scope_caps(0, 0) == "p: dynamic, e: dynamic"
    assert (
        scope_format.format_scope_caps(0, 0, effective_sieve_limit=316227)
        == "p: dynamic (p < 316227), e: dynamic"
    )
    # Mixed zero and non-zero caps
    assert (
        scope_format.format_scope_caps(0, 4, effective_sieve_limit=316227)
        == "p: dynamic (p < 316227), e <= 4"
    )
    assert scope_format.format_scope_caps(250000, 0) == "p < 250000, e: dynamic"
    # Fixed caps preserve exact numeric inequalities
    assert scope_format.format_scope_caps(250000, 4, 250000) == "p < 250000, e <= 4"

    # Guard against impossible zero bounds across all formatter outputs
    outputs = [
        scope_format.format_scope_notice(0, 0, True, 316227),
        scope_format.format_scope_summary(0, 0, True, 316227),
        scope_format.format_done_status(37, 43, 500, 0, 4, False, 316227),
        scope_format.format_panel_scope_line(0, 0, True, 316227),
        scope_format.format_trace_sieve_config(0, 316227),
        scope_format.format_trace_sieve_config(0, None),
        scope_format.format_trace_exponent_config(0),
        scope_format.format_trace_phase1_loop(0, 0, 316227),
        scope_format.format_trace_phase1_loop(0, 0, None),
    ]
    joined = "\n".join(outputs)
    for forbidden in (
        "p < 0",
        "e <= 0",
        "primes up to 0",
        "2e in {2..0}",
        "2e ∈ {2..0}",
    ):
        assert forbidden not in joined


def test_default_zero_sentinel_run_effective_sieve_telemetry_and_render(
    monkeypatch, tmp_path
):
    """Default run (sieve_limit=0, max_exponent=0) renders dynamic scope + effective sieve and updates banner."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    class FakeScreen:
        def __init__(self, h=40, w=120):
            self.h = h
            self.w = w
            self.writes = []

        def getmaxyx(self):
            return (self.h, self.w)

        def erase(self):
            self.writes.clear()

        def addstr(self, y, x, text, attr=0):
            self.writes.append(text)

        def refresh(self):
            pass

    monkeypatch.setattr(
        sys,
        "argv",
        [
            "run_gui.py",
            "--headless",
            "--min",
            "37",
            "--max",
            "43",
            "--sieve-limit",
            "0",
            "--max-exponent",
            "0",
        ],
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())
    gui.script_dir = str(tmp_path)
    gui.stdscr = FakeScreen(h=40, w=120)

    # Before SearchScope arrives: never claim exhaustive, never render p < 0 or e <= 0
    gui._render()
    pre_rendered = "\n".join(gui.stdscr.writes)
    assert "(Prototype — Non-Exhaustive)" in pre_rendered
    assert "p: dynamic, e: dynamic" in pre_rendered
    assert "p < 0" not in pre_rendered
    assert "e <= 0" not in pre_rendered

    # Emit exhaustive SearchScope with effective_sieve_limit
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "search_scope",
                "target_min_log10": 37,
                "target_max_log10": 43,
                "sieve_limit": 0,
                "effective_sieve_limit": 316227,
                "max_exponent": 0,
                "exhaustive": True,
            },
        }
    )
    gui._process_queue()
    gui._render()

    rendered = "\n".join(gui.stdscr.writes)
    assert "(Exhaustive)" in rendered
    assert "Non-Exhaustive" not in rendered
    assert "p: dynamic (p < 316227), e: dynamic" in rendered
    assert "p: dynamic (p < 316227), e: dynamic (exhaustive)" in gui.search_scope_status
    assert "p < 0" not in rendered
    assert "e <= 0" not in rendered

    # Export telemetry: raw numeric 0s preserved + optional effective_sieve_limit added
    gui._export_telemetry()
    telemetry_data = json.loads(
        (tmp_path / "telemetry.json").read_text(encoding="utf-8")
    )
    assert telemetry_data["sieve_limit"] == 0
    assert telemetry_data["max_exponent"] == 0
    assert telemetry_data["effective_sieve_limit"] == 316227
    assert telemetry_data["exhaustive"] is True
    assert telemetry_data["search_scope"] == {
        "sieve_limit": 0,
        "effective_sieve_limit": 316227,
        "max_exponent": 0,
        "exhaustive": True,
    }


def test_mixed_cap_non_exhaustive_run_renders_dynamic_and_fixed(monkeypatch, tmp_path):
    """Mixed caps (sieve_limit=0, max_exponent=4) format zero cap as dynamic and fixed cap as e <= 4."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    monkeypatch.setattr(
        sys,
        "argv",
        [
            "run_gui.py",
            "--headless",
            "--min",
            "37",
            "--max",
            "43",
            "--sieve-limit",
            "0",
            "--max-exponent",
            "4",
        ],
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "search_scope",
                "target_min_log10": 37,
                "target_max_log10": 43,
                "sieve_limit": 0,
                "effective_sieve_limit": 316227,
                "max_exponent": 4,
                "exhaustive": False,
            },
        }
    )
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "done",
                "target_min_log10": 37,
                "target_max_log10": 43,
                "elapsed_ms": 321,
                "exhaustive": False,
                "sieve_limit": 0,
                "effective_sieve_limit": 316227,
                "max_exponent": 4,
            },
        }
    )
    gui._process_queue()

    assert gui.search_exhaustive is False
    assert "p: dynamic (p < 316227), e <= 4" in gui.status_text
    assert "p: dynamic (p < 316227), e <= 4" in gui.scope_notice
    assert "non-exhaustive" in gui.search_scope_status
    assert "p < 0" not in gui.status_text
    assert "p < 0" not in gui.scope_notice


def test_dynamic_header_builders_width_custom_bounds_and_compact_render(
    monkeypatch, tmp_path
):
    """Dynamic full and compact headers reflect live target bounds and exhaustive state within 65 chars."""
    # Strict 65-character box width even for long target bounds
    for target_bound in (
        "10^37 < N < 10^43",
        "10^38 < N < 10^41",
        "10^123456789 < N < 10^98765432101234567890",
    ):
        for exhaustive in (False, True):
            lines = run_gui.build_header_art(target_bound, exhaustive=exhaustive)
            assert len(lines) == 5
            assert all(len(line) == 65 for line in lines)

    non_exh = "\n".join(run_gui.build_header_art("10^38 < N < 10^41", exhaustive=False))
    assert "10^38 < N < 10^41" in non_exh
    assert "(Prototype — Non-Exhaustive)" in non_exh
    assert "Lean4 + Rust Prototype Engine" in non_exh
    assert "Verification Engine" not in non_exh

    exh = "\n".join(run_gui.build_header_art("10^38 < N < 10^41", exhaustive=True))
    assert "10^38 < N < 10^41" in exh
    assert "(Exhaustive)" in exh
    assert "Lean4 + Rust Verification Engine" in exh
    assert "Prototype" not in exh
    assert "Non-Exhaustive" not in exh

    assert (
        run_gui.build_compact_header("10^38 < N < 10^41", exhaustive=False)
        == "UALBF — Quasiperfect Search | 10^38 < N < 10^41 (Non-Exhaustive)"
    )
    assert (
        run_gui.build_compact_header("10^38 < N < 10^41", exhaustive=True)
        == "UALBF — Quasiperfect Search | 10^38 < N < 10^41 (Exhaustive)"
    )

    # Compact 70x24 terminal renders dynamic custom bounds and updates on SearchScope
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    class FakeScreen:
        def __init__(self, h=24, w=70):
            self.h = h
            self.w = w
            self.writes = []

        def getmaxyx(self):
            return (self.h, self.w)

        def erase(self):
            self.writes.clear()

        def addstr(self, y, x, text, attr=0):
            self.writes.append(text)

        def refresh(self):
            pass

    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--min", "38", "--max", "41"]
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())
    gui.stdscr = FakeScreen(h=24, w=70)
    gui._render()
    compact_pre = "\n".join(gui.stdscr.writes)
    assert "10^38 < N < 10^41" in compact_pre
    assert "Non-Exhaustive" in compact_pre

    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "search_scope",
                "target_min_log10": 38,
                "target_max_log10": 41,
                "sieve_limit": 0,
                "effective_sieve_limit": 316227,
                "max_exponent": 0,
                "exhaustive": True,
            },
        }
    )
    gui._process_queue()
    gui._render()
    compact_post = "\n".join(gui.stdscr.writes)
    assert "10^38 < N < 10^41 (Exhaustive)" in compact_post


def test_trace_log_default_zero_sentinels_show_dynamic_and_effective_sieve(
    monkeypatch, tmp_path
):
    """Trace log run header, Phase 1 header, and summary must render dynamic caps and effective sieve."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    monkeypatch.setattr(
        sys,
        "argv",
        [
            "run_gui.py",
            "--headless",
            "--min",
            "37",
            "--max",
            "43",
            "--sieve-limit",
            "0",
            "--max-exponent",
            "0",
        ],
    )
    gui = run_gui.CursesGUI(stdscr=None, args=run_gui.parse_args())

    trace_path = tmp_path / "engine_trace.log"
    done_json = json.dumps(
        {
            "event": "done",
            "target_min_log10": 37,
            "target_max_log10": 43,
            "elapsed_ms": 1200,
            "exhaustive": True,
            "sieve_limit": 0,
            "effective_sieve_limit": 316227,
            "max_exponent": 0,
        }
    )
    with open(trace_path, "w", encoding="utf-8") as f:
        gui._trace_write_run_header(f, ["cargo", "run", "--release"])
        gui._trace_write_phase1_start(
            f, "[2026-01-01 00:00:00]", effective_sieve_limit=316227
        )
        gui._trace_write_verification_result(
            f,
            "[2026-01-01 00:00:01]",
            done_json,
            total_elapsed=1.2,
            phase1_dur=0.2,
            phase2_dur=1.0,
        )

    content = trace_path.read_text(encoding="utf-8")
    assert "dynamic (derived from target bound / prefix stop)" in content
    assert "dynamic (unbounded; derived from target bound)" in content
    assert "odd prime p < 316,227 (dynamic) and even exponent 2e (dynamic):" in content
    assert "Active caps: p: dynamic (p < 316,227), e: dynamic." in content
    for forbidden in (
        "p < 0",
        "e <= 0",
        "primes up to 0",
        "2e in {2..0}",
        "2e ∈ {2..0}",
    ):
        assert forbidden not in content


def test_cli_help_explains_zero_dynamic_semantics(capsys):
    """CLI --help for --sieve-limit and --max-exponent must document 0 as dynamic/unbounded."""
    with pytest.raises(SystemExit) as exc_info:
        run_gui.parse_args(["--help"])
    assert exc_info.value.code == 0
    help_text = " ".join(capsys.readouterr().out.split())
    assert "--sieve-limit" in help_text
    assert "0 = dynamic" in help_text
    assert "--max-exponent" in help_text
    assert "0 = dynamic/unbounded" in help_text


def test_width_aware_scope_formatters_preserve_defaults_and_prioritize_warnings():
    """Width-aware scope formatters keep full defaults when max_width is None and protect caveats when narrow."""
    # Default calls without max_width remain backward compatible
    assert (
        scope_format.format_scope_summary(250_000, 4, False)
        == "p < 250000, e <= 4 (non-exhaustive)"
    )
    assert (
        scope_format.format_done_scope_status(37, 43, False)
        == "10^37..10^43 (non-exhaustive)"
    )
    assert (
        scope_format.format_panel_scope_line(250_000, 4, False)
        == "Scope: p < 250000, e <= 4 (non-exhaustive — no lower bound established)"
    )

    # Narrow widths (70-col right col = 19 chars, 80-col right col = 24 chars) keep non-exhaustive intact
    for width in (19, 24):
        summary = scope_format.format_scope_summary(250_000, 4, False, max_width=width)
        assert len(summary) <= width
        assert "non-exhaustive" in summary
        done_status = scope_format.format_done_scope_status(
            37, 43, False, max_width=width
        )
        assert len(done_status) <= width
        assert "non-exhaustive" in done_status

    # Narrow panel scope line (70-col = 64 chars, 80-col = 74 chars) preserves full caveat
    for width in (64, 74):
        panel_line = scope_format.format_panel_scope_line(
            250_000_000, 16, False, max_width=width
        )
        assert len(panel_line) <= width
        assert "non-exhaustive" in panel_line
        assert "no lower bound established" in panel_line


def test_format_pruning_strip_progressive_compaction():
    """format_pruning_strip uses full labels when wide, compact labels at 70-80 cols, and K/M/B suffixes if huge."""
    from dashboard.rendering import format_pruning_strip

    # Full labels fit in 94 chars (100-col terminal)
    wide = format_pruning_strip(123_456_789, 98_765_432, 11_223_344, max_width=94)
    assert len(wide) <= 94
    assert "AbundancePrune: 123,456,789" in wide
    assert "RaycastPrune: 98,765,432" in wide
    assert "BoundaryPrune: 11,223,344" in wide

    # Compact labels fit 9-digit exact counts in 64 chars (70-col terminal)
    narrow = format_pruning_strip(123_456_789, 98_765_432, 11_223_344, max_width=64)
    assert len(narrow) <= 64
    assert "Abund: 123,456,789" in narrow
    assert "Ray: 98,765,432" in narrow
    assert "Bound: 11,223,344" in narrow

    # Very large counts abbreviate with K/M/B suffixes instead of slicing mid-number
    huge = format_pruning_strip(12_345_678_901, 456_789_012, 789_012, max_width=50)
    assert len(huge) <= 50
    assert "Abund: 12.3B" in huge
    assert "Ray: 457M" in huge
    assert "Bound: 789K" in huge
