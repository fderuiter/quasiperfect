"""Tests for structured Candidate, DFSInterrupted, UnresolvedCandidate, and TelemetrySummary handling."""

import json
import sys

import pytest
import run_gui

from dashboard.layout import compute_footer_layout, compute_footer_text
from dashboard.lifecycle import RunState


@pytest.fixture(autouse=True)
def _isolate_dashboard_script_dir(monkeypatch, tmp_path):
    """Isolate run_gui._SCRIPT_DIR so logs/telemetry files never leak between tests."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))


def _make_headless_gui(monkeypatch, extra_args: list[str] | None = None):
    """Instantiate CursesGUI in headless mode without spawning background threads."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    argv = ["run_gui.py", "--headless", *(extra_args or [])]
    monkeypatch.setattr(sys, "argv", argv)
    args = run_gui.parse_args()
    return run_gui.CursesGUI(stdscr=None, args=args)


@pytest.mark.parametrize(
    "line,expected_type",
    [
        (
            json.dumps(
                {
                    "event": "candidate",
                    "len": 3,
                    "factors_str": "3^2, 5^2, 7^2",
                    "rem_str": "11^2",
                }
            ),
            "Candidate",
        ),
        (
            json.dumps(
                {
                    "Candidate": {
                        "len": 3,
                        "factors_str": "3^2, 5^2, 7^2",
                        "rem_str": "11^2",
                    }
                }
            ),
            "Candidate",
        ),
        (
            json.dumps(
                {
                    "event": "dfs_interrupted",
                    "total_branches": 500,
                    "ap": 100,
                    "rp": 25,
                    "bp": 5,
                    "math_interruptions": 2,
                    "error_metadata": "overflow in division",
                }
            ),
            "DFSInterrupted",
        ),
        (
            json.dumps(
                {
                    "event": "d_f_s_interrupted",
                    "total_branches": 500,
                    "ap": 100,
                    "rp": 25,
                    "bp": 5,
                    "math_interruptions": 2,
                    "error_metadata": "overflow in division",
                }
            ),
            "DFSInterrupted",
        ),
        (
            json.dumps(
                {
                    "DFSInterrupted": {
                        "total_branches": 500,
                        "ap": 100,
                        "rp": 25,
                        "bp": 5,
                        "math_interruptions": 2,
                        "error_metadata": "overflow in division",
                    }
                }
            ),
            "DFSInterrupted",
        ),
        (
            json.dumps(
                {
                    "event": "unresolved_candidate",
                    "n_l": "9",
                    "z": "5",
                    "required_s_r": "19",
                    "reason": "ecm budget exceeded",
                }
            ),
            "UnresolvedCandidate",
        ),
        (
            json.dumps(
                {
                    "UnresolvedCandidate": {
                        "n_l": "9",
                        "z": "5",
                        "required_s_r": "19",
                        "reason": "ecm budget exceeded",
                    }
                }
            ),
            "UnresolvedCandidate",
        ),
        (
            json.dumps(
                {
                    "event": "telemetry_summary",
                    "total_branches": 10000,
                    "abundance_pruned": 8000,
                    "raycast_pruned": 1500,
                    "boundary_pruned": 250,
                    "math_interruptions": 0,
                }
            ),
            "TelemetrySummary",
        ),
        (
            json.dumps(
                {
                    "TelemetrySummary": {
                        "total_branches": 10000,
                        "abundance_pruned": 8000,
                        "raycast_pruned": 1500,
                        "boundary_pruned": 250,
                        "math_interruptions": 0,
                    }
                }
            ),
            "TelemetrySummary",
        ),
    ],
)
def test_parse_and_normalize_new_search_events(line: str, expected_type: str):
    """_parse_line_for_ui and _normalize_json_event recognize snake_case, d_f_s_* alias, and PascalCase forms."""
    parsed = run_gui.CursesGUI._parse_line_for_ui(None, line)
    assert parsed is not None
    assert parsed["type"] == "json_progress"
    ev_type, data = run_gui.CursesGUI._normalize_json_event(parsed["event"])
    assert ev_type == expected_type
    assert isinstance(data, dict)


def test_headless_handles_candidate_interrupted_unresolved_and_summary(
    monkeypatch, tmp_path, capsys
):
    """Structured JSON events update qp_found, pruning counters, telemetry.json, and emit headless stdout."""
    gui = _make_headless_gui(monkeypatch)
    gui.script_dir = str(tmp_path)

    events = [
        {
            "event": "candidate",
            "len": 4,
            "factors_str": "3^2, 5^2, 7^2, 11^2",
            "rem_str": "13^2",
        },
        {
            "event": "d_f_s_interrupted",
            "total_branches": 120,
            "ap": 40,
            "rp": 10,
            "bp": 2,
            "math_interruptions": 1,
            "error_metadata": "division overflow",
        },
        {
            "event": "unresolved_candidate",
            "n_l": "225",
            "z": "17",
            "required_s_r": "577",
            "reason": "factorization timeout",
        },
        {
            "event": "telemetry_summary",
            "total_branches": 50000,
            "abundance_pruned": 41000,
            "raycast_pruned": 7200,
            "boundary_pruned": 850,
            "math_interruptions": 0,
        },
    ]

    for ev in events:
        parsed = gui._parse_line_for_ui(json.dumps(ev))
        assert parsed is not None
        gui.queue.put(parsed)

    gui._process_queue()
    gui._export_telemetry()

    assert gui.qp_found == 1
    assert gui.processed_text == "50,000"
    assert gui.abundance_pruned == 41000
    assert gui.raycast_pruned == 7200
    assert gui.boundary_pruned == 850
    assert gui.eta_text == "0s"
    assert gui.progress_pct == 100.0

    # Verify headless stdout printed candidate, interruption, unresolved, and summary lines
    out = capsys.readouterr().out
    assert "QUASIPERFECT CANDIDATE FOUND" in out
    assert "3^2, 5^2, 7^2, 11^2" in out
    assert "DFS interrupted" in out
    assert "division overflow" in out
    assert "Unresolved candidate" in out
    assert "factorization timeout" in out
    assert "Telemetry summary" in out
    assert "raycast_pruned=7,200" in out
    assert "boundary_pruned=850" in out

    # Verify telemetry.json includes qp_found and updated pruning totals
    telemetry_path = tmp_path / "telemetry.json"
    assert telemetry_path.exists()
    exported = json.loads(telemetry_path.read_text(encoding="utf-8"))
    assert exported["qp_found"] == 1
    assert exported["pruning"]["abundance_pruned"] == 41000
    assert exported["pruning"]["raycast_pruned"] == 7200
    assert exported["pruning"]["boundary_pruned"] == 850


def test_pipeline_writes_candidate_banner_summary_box_and_runtime_env(
    monkeypatch, tmp_path
):
    """_run_engine_subprocess writes Candidate banner, TelemetrySummary DFS box, and actual runtime env vars."""
    gui = _make_headless_gui(monkeypatch, extra_args=["--threads", "3"])
    gui.script_dir = str(tmp_path)
    gui.bound_min = 35
    gui.bound_max = 37
    gui.sieve_limit = 1000
    gui.max_exponent = 4
    gui.prefix_stop = 100000

    emitted_lines = [
        json.dumps({"event": "phase", "phase": 2, "name": "DFS"}),
        json.dumps(
            {
                "event": "candidate",
                "len": 2,
                "factors_str": "3^2, 5^2",
                "rem_str": "7^2",
            }
        ),
        json.dumps(
            {
                "event": "unresolved_candidate",
                "n_l": "9",
                "z": "5",
                "required_s_r": "19",
                "reason": "limit",
            }
        ),
        json.dumps(
            {
                "event": "telemetry_summary",
                "total_branches": 9876,
                "abundance_pruned": 5432,
                "raycast_pruned": 321,
                "boundary_pruned": 45,
                "math_interruptions": 0,
            }
        ),
        json.dumps(
            {
                "event": "done",
                "target_min_log10": 35,
                "target_max_log10": 37,
                "elapsed_ms": 500,
                "exhaustive": True,
                "sieve_limit": 1000,
                "max_exponent": 4,
            }
        ),
    ]

    orig_start = gui.process_runner.start
    captured_env: dict[str, str] = {}

    def fake_start(cmd, **kwargs):
        captured_env.update(kwargs.get("env", {}))
        script = "\n".join(f"print({line!r}, flush=True)" for line in emitted_lines)
        return orig_start([sys.executable, "-u", "-c", script], **kwargs)

    monkeypatch.setattr(gui.process_runner, "start", fake_start)

    ok = gui._run_engine(release=True)
    assert ok is True
    gui._process_queue()

    assert gui.qp_found == 1
    assert gui.abundance_pruned == 5432
    assert gui.raycast_pruned == 321
    assert gui.boundary_pruned == 45

    trace_path = tmp_path / "logs" / "engine_trace.log"
    trace_text = trace_path.read_text(encoding="utf-8")

    # Release run must NOT log RUST_BACKTRACE = 1 and must log actual runtime env vars
    assert "RUST_BACKTRACE" not in captured_env
    assert "RUST_BACKTRACE" not in trace_text
    assert "UALBF_THREADS" in trace_text
    assert "UALBF_CHECKPOINT_PATH" in trace_text
    assert "UALBF_NO_RESUME" in trace_text

    # Candidate banner, unresolved error, and DFS summary box with raycast/boundary totals
    assert "████" in trace_text
    assert '"event": "candidate"' in trace_text or '"event":"candidate"' in trace_text
    assert "✗ ERROR:" in trace_text
    assert "DFS COMPLETE" in trace_text
    assert "9876" in trace_text
    assert "5432" in trace_text
    assert "Ray-cast rejections:" in trace_text
    assert "321" in trace_text
    assert "Boundary-pruned:" in trace_text
    assert "45" in trace_text


def test_trace_write_run_header_debug_vs_release_env(monkeypatch, tmp_path):
    """_trace_write_run_header omits RUST_BACKTRACE in release mode and includes it in debug mode."""
    gui_release = _make_headless_gui(monkeypatch)
    rel_path = tmp_path / "release_trace.log"
    with open(rel_path, "w", encoding="utf-8") as f:
        gui_release._trace_write_run_header(f, ["cargo", "run", "--release"])
    assert "RUST_BACKTRACE" not in rel_path.read_text(encoding="utf-8")

    gui_debug = _make_headless_gui(monkeypatch, extra_args=["--debug"])
    dbg_path = tmp_path / "debug_trace.log"
    with open(dbg_path, "w", encoding="utf-8") as f:
        gui_debug._trace_write_run_header(f, ["cargo", "run"])
    assert "RUST_BACKTRACE" in dbg_path.read_text(encoding="utf-8")


@pytest.mark.parametrize("width", [70, 80, 95, 100, 120])
@pytest.mark.parametrize("paused", [False, True])
def test_footer_surfaces_v_level_hint_without_collision(width: int, paused: bool):
    """Footer includes v=Level when log panel is visible and fits before timestamp."""
    ts = " 12:34:56 "
    raw = compute_footer_text(
        RunState.RUNNING_ENGINE,
        width=width,
        paused=paused,
        log_visible_rows=2,
    )
    assert "v=Level" in raw
    fl = compute_footer_layout(
        24,
        width,
        RunState.RUNNING_ENGINE,
        timestamp=ts,
        paused=paused,
        log_visible_rows=2,
    )
    assert fl.text_x + len(fl.text) <= fl.max_text_w
    assert fl.text_x + len(fl.text) < fl.timestamp_x
    if not paused:
        assert "v=Level" in fl.text

    without_logs = compute_footer_text(
        RunState.RUNNING_ENGINE,
        width=width,
        paused=paused,
        log_visible_rows=0,
    )
    assert "v=Level" not in without_logs
