"""
Modular unit and headless pipeline integration tests for terminal dashboard (run_gui.py).
"""

import builtins
import collections
import json
import os
import select
import sys
from pathlib import Path

import pytest
import run_gui

rust_engine_dir = Path(__file__).parent.parent / "rust-engine"


@pytest.fixture(autouse=True)
def _isolate_dashboard_script_dir(monkeypatch, tmp_path):
    """Isolate run_gui._SCRIPT_DIR so persisted logs/bound_history.json never leaks between tests."""
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(tmp_path))


# ==============================================================================
# 1. CLI Argument Parsing Unit Tests
# ==============================================================================


def test_parse_args_defaults(monkeypatch):
    """Test parse_args default parameter values."""
    monkeypatch.setattr(sys, "argv", ["run_gui.py"])
    args = run_gui.parse_args()

    assert args.min == run_gui.VERIFIED_BASELINE_EXP
    assert args.max == run_gui._MAX_EXP
    assert args.sieve_limit == run_gui._SIEVE_LIMIT
    assert args.max_exponent == run_gui._MAX_EXPONENT
    assert args.prefix_stop == run_gui._PREFIX_STOP
    assert args.auto_raise is False
    assert args.raise_step == 2
    assert args.skip_lean_build is False
    assert args.debug is False
    assert args.headless is False


def test_parse_args_overrides(monkeypatch):
    """Test parse_args with custom CLI argument overrides."""
    custom_args = [
        "run_gui.py",
        "--min",
        "40",
        "--max",
        "45",
        "--sieve-limit",
        "500000",
        "--max-exponent",
        "6",
        "--prefix-stop",
        "200000000000",
        "--auto-raise",
        "--raise-step",
        "5",
        "--skip-lean-build",
        "--debug",
        "--headless",
    ]
    monkeypatch.setattr(sys, "argv", custom_args)
    args = run_gui.parse_args()

    assert args.min == 40
    assert args.max == 45
    assert args.sieve_limit == 500000
    assert args.max_exponent == 6
    assert args.prefix_stop == 200000000000
    assert args.auto_raise is True
    assert args.raise_step == 5
    assert args.skip_lean_build is True
    assert args.debug is True
    assert args.headless is True


# ==============================================================================
# 2. LeanProofStatus Unit Tests
# ==============================================================================


def test_lean_proof_status_scan(tmp_path, monkeypatch):
    """Test LeanProofStatus theorem scanning and checksum extraction."""
    manifest_data = {
        "verified_logic_hash": "a1b2c3d4e5f67890" * 4,
        "theorems": [
            {
                "name": "UALBF.QPN.qpn_is_odd_square",
                "status": "verified",
                "checksum": "chk_verified_123",
            },
            {
                "name": "UALBF.QPN.sorry_thm",
                "status": "sorry",
                "checksum": "chk_sorry_456",
            },
            {
                "name": "UALBF.QPN.unverified_thm",
                "status": "unverified",
                "checksum": "chk_unverified_789",
            },
            {
                "name": "UALBF.QPN.axiom_thm",
                "status": "axiom",
                "checksum": "chk_axiom_012",
            },
            {
                "name": "UALBF.QPN.axiomatic_thm",
                "status": "axiomatic",
                "checksum": "chk_axiomatic_345",
            },
        ],
    }
    manifest_file = tmp_path / "proof_manifest.json"
    manifest_file.write_text(json.dumps(manifest_data), encoding="utf-8")

    monkeypatch.setenv("UALBF_PROOF_MANIFEST", str(manifest_file))

    lps = run_gui.LeanProofStatus(str(tmp_path))
    lps.scan()

    assert lps.verified_logic_hash == "a1b2c3d4e5f67890" * 4
    assert lps.theorems["qpn_is_odd_square"] == "verified"
    assert lps.theorems["sorry_thm"] == "sorry"
    assert lps.theorems["unverified_thm"] == "sorry"  # unverified -> sorry
    assert lps.theorems["axiom_thm"] == "axiom"
    assert lps.theorems["axiomatic_thm"] == "axiomatic"

    assert lps.sorry_count == 2
    assert lps.axiom_count == 2
    assert lps.hashes["qpn_is_odd_square"] == "chk_verified_123"


def test_lean_proof_status_missing_manifest(tmp_path, monkeypatch):
    """Test LeanProofStatus handling when proof_manifest.json is missing or corrupted."""
    missing_file = tmp_path / "non_existent_manifest.json"
    monkeypatch.setenv("UALBF_PROOF_MANIFEST", str(missing_file))

    lps = run_gui.LeanProofStatus(str(tmp_path))
    lps.scan()

    assert lps.sorry_count == 0
    assert lps.axiom_count == 0
    assert lps.theorems == {}

    # Corrupted manifest
    corrupt_file = tmp_path / "corrupt_manifest.json"
    corrupt_file.write_text("invalid json {", encoding="utf-8")
    monkeypatch.setenv("UALBF_PROOF_MANIFEST", str(corrupt_file))

    lps_corrupt = run_gui.LeanProofStatus(str(tmp_path))
    lps_corrupt.scan()

    assert lps_corrupt.sorry_count == 0
    assert lps_corrupt.axiom_count == 0


# ==============================================================================
# 3. Regex Log Extraction Unit Tests (_parse_line_for_ui)
# ==============================================================================


def test_parse_line_for_ui_patterns():
    """Test regex log extraction in _parse_line_for_ui against engine output lines."""
    # Progress update tick with (N total) format
    line_update = (
        "PROGRESS|UPDATE| P-Active: 3, 5, 7 (3 total) | Prefixes: 123 | AbPruned: 456"
    )
    res_update = run_gui.CursesGUI._parse_line_for_ui(None, line_update)
    assert res_update["type"] == "progress_update"
    assert res_update["active_str"] == "3, 5, 7 (3 total)"
    assert res_update["active_cnt"] == 3
    assert res_update["ab_pruned"] == 456

    # Progress update tick without (N total) format
    line_update_no_total = (
        "PROGRESS|UPDATE| P-Active: 3, 5, 7, 11 | Prefixes: 100 | AbPruned: 200"
    )
    res_update_no_total = run_gui.CursesGUI._parse_line_for_ui(
        None, line_update_no_total
    )
    assert res_update_no_total["type"] == "progress_update"
    assert res_update_no_total["active_str"] == "3, 5, 7, 11"
    assert res_update_no_total["active_cnt"] == 4
    assert res_update_no_total["ab_pruned"] == 200

    # JSON progress events (internally-tagged snake_case SearchEvent NDJSON)
    line_json_phase = '{"event":"phase","phase":1,"name":"Legendre-Cattaneo Sieve"}'
    res_json_phase = run_gui.CursesGUI._parse_line_for_ui(None, line_json_phase)
    assert res_json_phase["type"] == "json_progress"
    assert res_json_phase["event"]["event"] == "phase"
    assert res_json_phase["event"]["phase"] == 1

    line_json_sieve = '{"event":"sieve_progress","current_count":128,"total_primes":1000,"prime":719,"rate":2560.5,"trial_only":120,"ecm_calls":8,"factor_time_ms":42}'
    res_json_sieve = run_gui.CursesGUI._parse_line_for_ui(None, line_json_sieve)
    assert res_json_sieve["type"] == "json_progress"
    assert res_json_sieve["event"]["event"] == "sieve_progress"
    assert res_json_sieve["event"]["current_count"] == 128

    line_json_status = '{"event":"status_update","c":100,"total_weight_scaled":1000,"comp":50,"pr":12,"active_str":"3, 5","prefixes":10,"ap":5}'
    res_json_status = run_gui.CursesGUI._parse_line_for_ui(None, line_json_status)
    assert res_json_status["type"] == "json_progress"
    assert res_json_status["event"]["event"] == "status_update"
    assert res_json_status["event"]["c"] == 100

    line_json_dfs = '{"event":"dfs_complete","total_branches":200,"ap":150,"rp":20,"bp":3,"math_interruptions":0,"range":{"start_bound":[],"end_bound":[]}}'
    res_json_dfs = run_gui.CursesGUI._parse_line_for_ui(None, line_json_dfs)
    assert res_json_dfs["type"] == "json_progress"
    assert res_json_dfs["event"]["event"] == "dfs_complete"
    assert res_json_dfs["event"]["total_branches"] == 200

    line_json_done = (
        '{"event":"done","target_min_log10":35,"target_max_log10":37,"elapsed_ms":1234}'
    )
    res_json_done = run_gui.CursesGUI._parse_line_for_ui(None, line_json_done)
    assert res_json_done["type"] == "json_progress"
    assert res_json_done["event"]["event"] == "done"
    assert res_json_done["event"]["target_min_log10"] == 35

    # Corrupted JSON starting with { falls back gracefully to unstructured
    line_json_corrupt = '{"event":"phase", invalid_json_syntax'
    res_json_corrupt = run_gui.CursesGUI._parse_line_for_ui(None, line_json_corrupt)
    assert res_json_corrupt["type"] == "unstructured"

    # Valid JSON without string "event" key falls back to unstructured
    line_json_non_event = '{"foo":"bar"}'
    res_json_non_event = run_gui.CursesGUI._parse_line_for_ui(None, line_json_non_event)
    assert res_json_non_event["type"] == "unstructured"

    # Init marker
    res_init = run_gui.CursesGUI._parse_line_for_ui(
        None, "=== UALBF Engine Initializing ==="
    )
    assert res_init["type"] == "init"

    # Target bound
    line_target = "Target Bound: 10^35 < N < 10^37"
    res_target = run_gui.CursesGUI._parse_line_for_ui(None, line_target)
    assert res_target["type"] == "target_bound"
    assert res_target["min"] == "35"
    assert res_target["max"] == "37"

    # Sieve configuration
    line_sieve = "Sieve: Limit=250000"
    res_sieve = run_gui.CursesGUI._parse_line_for_ui(None, line_sieve)
    assert res_sieve["type"] == "sieve"
    assert res_sieve["line"] == "Sieve: Limit=250000"

    # Retained/Pruned
    line_rp = "Retained: 1,234, Pruned: 5,678"
    res_rp = run_gui.CursesGUI._parse_line_for_ui(None, line_rp)
    assert res_rp["type"] == "retained_pruned"
    assert res_rp["retained"] == "1,234"
    assert res_rp["pruned"] == "5,678"

    # DFS complete text
    line_dfs = "DFS complete. Abundance-pruned: 100 | Topological-pruned: 200 | Conflicts learned: 50"
    res_dfs = run_gui.CursesGUI._parse_line_for_ui(None, line_dfs)
    assert res_dfs["type"] == "dfs_complete"
    assert res_dfs["ab_pruned"] == 100
    assert res_dfs["z3"] == 200
    assert res_dfs["conflicts"] == 50

    # Quasiperfect discovery
    line_qp = "QUASIPERFECT NUMBER FOUND N=12345"
    res_qp = run_gui.CursesGUI._parse_line_for_ui(None, line_qp)
    assert res_qp["type"] == "qp_found"

    # Overflow
    line_of = "overflow: threshold exceeded"
    res_of = run_gui.CursesGUI._parse_line_for_ui(None, line_of)
    assert res_of["type"] == "overflow"

    # Unstructured fallback
    line_unstructured = "random telemetry log message"
    res_unstructured = run_gui.CursesGUI._parse_line_for_ui(None, line_unstructured)
    assert res_unstructured["type"] == "unstructured"
    assert res_unstructured["line"] == "random telemetry log message"


# ==============================================================================
# 4. Headless Pipeline Integration Tests
# ==============================================================================


def test_curses_gui_headless_queue_processing(monkeypatch, tmp_path):
    """Test CursesGUI state updates and queue processing in headless mode."""
    # Prevent threads and draw loop from blocking
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)

    # Change directory so telemetry.json writes into tmp_path
    monkeypatch.chdir(tmp_path)

    monkeypatch.setattr(
        sys, "argv", ["run_gui.py", "--headless", "--min", "35", "--max", "37"]
    )
    args = run_gui.parse_args()

    gui = run_gui.CursesGUI(stdscr=None, args=args)
    gui.script_dir = str(tmp_path)

    # Inject messages into queue in logical pipeline execution order
    gui.queue.put({"type": "init"})
    gui.queue.put({"type": "lean_build", "sub": "START"})
    gui.queue.put({"type": "lean_build", "sub": "OK"})
    gui.queue.put({"type": "lean_log", "text": "Building module..."})
    gui.queue.put({"type": "lean_scan", "sorry": 0, "axiom": 0})
    gui.queue.put({"type": "target_bound", "min": "35", "max": "37"})
    gui.queue.put({"type": "retained_pruned", "retained": "120", "pruned": "880"})
    # Phase 1: Legendre-Cattaneo Sieve
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "phase",
                "phase": 1,
                "name": "Legendre-Cattaneo Sieve",
            },
        }
    )
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "sieve_progress",
                "current_count": 250,
                "total_primes": 1000,
                "prime": 1583,
                "rate": 500.0,
                "trial_only": 240,
                "ecm_calls": 10,
                "factor_time_ms": 12,
            },
        }
    )
    gui._process_queue()

    assert gui.phase_num == "1"
    assert "Legendre-Cattaneo Sieve" in gui.phase_text
    assert gui.progress_pct == 25.0
    assert gui.processed_text == "250 / 1,000"
    assert gui.rate_text == "500 p/s"
    assert gui.eta_text not in ("—", "Calculating...")
    assert gui.active_primes_str == "1583"
    assert gui.active_primes_cnt == 1
    assert gui.throughput_hist == [500.0]

    # Export telemetry during Phase 1 and verify live updates
    gui._export_telemetry()
    telemetry_file = tmp_path / "telemetry.json"
    assert telemetry_file.exists()
    phase1_telemetry = json.loads(telemetry_file.read_text(encoding="utf-8"))
    assert phase1_telemetry["progress_percentage"] == 25.0
    assert phase1_telemetry["candidate_rate"] == "500 p/s"
    assert phase1_telemetry["eta"] == gui.eta_text

    # Phase 2: Fused DFS Construction & Ray-Casting
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "phase",
                "phase": 2,
                "name": "Fused DFS Construction & Ray-Casting",
            },
        }
    )
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "status_update",
                "c": 50,
                "total_weight_scaled": 100,
                "comp": 50,
                "pr": 10,
                "active_str": "3, 5, 7",
                "prefixes": 5,
                "ap": 2,
            },
        }
    )
    gui._process_queue()

    assert gui.phase_num == "2"
    assert gui.progress_pct == 50.0
    assert gui.processed_text == "50"
    assert gui.rate_text.endswith("p/s")
    assert gui.eta_text not in ("—", "Calculating...")
    assert gui.abundance_pruned == 2
    assert gui.active_primes_str == "3, 5, 7"
    assert gui.active_primes_cnt == 3
    assert len(gui.throughput_hist) == 2

    # Export telemetry during Phase 2 and verify live updates
    gui._export_telemetry()
    phase2_telemetry = json.loads(telemetry_file.read_text(encoding="utf-8"))
    assert phase2_telemetry["progress_percentage"] == 50.0
    assert phase2_telemetry["candidate_rate"].endswith("p/s")
    assert phase2_telemetry["eta"] == gui.eta_text

    # Completion sequence: dfs_complete -> overflow -> qp_found -> done -> success_exit
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "dfs_complete",
                "total_branches": 200,
                "ap": 15,
                "rp": 8,
                "bp": 3,
                "math_interruptions": 0,
                "range": {"start_bound": [], "end_bound": []},
            },
        }
    )
    gui.queue.put({"type": "overflow"})
    gui.queue.put({"type": "qp_found", "line": "QUASIPERFECT NUMBER FOUND N=100"})
    gui.queue.put(
        {
            "type": "json_progress",
            "event": {
                "event": "done",
                "target_min_log10": 35,
                "target_max_log10": 37,
                "elapsed_ms": 50,
            },
        }
    )
    gui.queue.put({"type": "success_exit"})

    gui._process_queue()

    assert gui.lean_initialized is True
    assert gui.target_bound == "10^35 < N < 10^37"
    assert gui.retained_comps == "120"
    assert gui.pruned_comps == "880"
    assert gui.abundance_pruned == 15
    assert gui.processed_text == "200"
    assert gui.overflow_count == 1
    assert gui.qp_found == 1
    assert gui.phase_num == "4"
    assert gui.progress_pct == 100.0
    assert gui.eta_text == "Done"
    assert gui.finished is True

    # Test final export telemetry
    gui._export_telemetry()
    assert telemetry_file.exists()
    telemetry_data = json.loads(telemetry_file.read_text(encoding="utf-8"))
    assert telemetry_data["progress_percentage"] == 100.0
    assert telemetry_data["eta"] == "Done"
    assert "target_bounds" in telemetry_data
    assert "lean_statuses" in telemetry_data


def test_curses_gui_headless_pipeline_auto_raise(monkeypatch, tmp_path):
    """Test headless pipeline execution with mock subprocesses and auto-raising bounds."""
    monkeypatch.chdir(tmp_path)

    runs_count = [0]

    def mock_run_engine(self, release):
        runs_count[0] += 1
        if runs_count[0] == 1:
            # First run for 35..37 succeeds
            self.queue.put(
                {
                    "type": "json_progress",
                    "event": {
                        "event": "done",
                        "target_min_log10": self.bound_min,
                        "target_max_log10": self.bound_max,
                        "elapsed_ms": 20,
                    },
                }
            )
            self.queue.put({"type": "success_exit"})
            return True
        else:
            # Second run auto-raised to 37..39, terminate loop
            self.queue.put(
                {
                    "type": "json_progress",
                    "event": {
                        "event": "done",
                        "target_min_log10": self.bound_min,
                        "target_max_log10": self.bound_max,
                        "elapsed_ms": 20,
                    },
                }
            )
            self.queue.put({"type": "success_exit"})
            self.running = False
            return True

    def mock_run_lake_build(self, lean_project_dir, q):
        self.build_ok = True
        q.put({"type": "lean_build", "sub": "OK"})

    def mock_scan(self):
        self.sorry_count = 0
        self.axiom_count = 0
        self.theorems = {"qpn_is_odd_square": "verified"}

    def mock_draw_loop(self):
        # In headless mode, process queue and wait until running becomes False
        while self.running:
            self._process_queue()

    monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", mock_run_engine)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", mock_draw_loop)
    monkeypatch.setattr(run_gui.LeanProofStatus, "run_lake_build", mock_run_lake_build)
    monkeypatch.setattr(run_gui.LeanProofStatus, "scan", mock_scan)

    monkeypatch.setattr(
        sys,
        "argv",
        [
            "run_gui.py",
            "--headless",
            "--min",
            "35",
            "--max",
            "37",
            "--auto-raise",
            "--raise-step",
            "2",
        ],
    )
    args = run_gui.parse_args()

    gui = run_gui.CursesGUI(stdscr=None, args=args)

    # After initialization, pipeline should have executed run 1 (35..37),
    # auto-raised to 37..39, executed run 2 (37..39), and terminated.
    assert runs_count[0] == 2
    assert len(gui.bound_history) == 2
    assert gui.bound_history[0][0] == 35
    assert gui.bound_history[0][1] == 37
    assert gui.bound_history[1][0] == 37
    assert gui.bound_history[1][1] == 39


def test_run_engine_structured_exit_codes_and_backtrace_env(monkeypatch, tmp_path):
    """Verify _run_engine distinguishes exit codes 0/2/3/crash and gates RUST_BACKTRACE on --debug."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)

    captured_envs = []

    class DummyStdout:
        def readline(self):
            return ""

    class DummyProc:
        def __init__(self, returncode):
            self.pid = 12345
            self.stdout = DummyStdout()
            self.returncode = returncode

        def poll(self):
            return self.returncode

        def wait(self, timeout=None):
            return self.returncode

        def terminate(self):
            pass

    monkeypatch.setattr(run_gui.select, "select", lambda r, w, x, t: (r, [], []))

    def run_case(argv, returncode):
        monkeypatch.setattr(sys, "argv", argv)
        args = run_gui.parse_args()
        gui = run_gui.CursesGUI(stdscr=None, args=args)
        gui.script_dir = str(tmp_path)

        def fake_popen(cmd, **kwargs):
            captured_envs.append(kwargs["env"].copy())
            return DummyProc(returncode)

        monkeypatch.setattr(run_gui.subprocess, "Popen", fake_popen)
        ok = gui._run_engine(not args.debug)
        gui._process_queue()
        return ok, gui

    # Default run (no --debug): RUST_BACKTRACE unset, exit code 2 -> config_error_exit
    monkeypatch.setenv("RUST_BACKTRACE", "1")
    ok, gui = run_case(["run_gui.py", "--headless"], 2)
    assert ok is False
    assert "RUST_BACKTRACE" not in captured_envs[-1]
    assert gui.status_text == "CONFIG ERROR (exit code 2)"

    # Exit code 3 -> manifest_error_exit
    ok, gui = run_case(["run_gui.py", "--headless"], 3)
    assert ok is False
    assert gui.status_text == "MANIFEST ERROR (exit code 3)"

    # Exit code 101 with --debug -> RUST_BACKTRACE=1 and crash_exit
    ok, gui = run_case(["run_gui.py", "--headless", "--debug"], 101)
    assert ok is False
    assert captured_envs[-1].get("RUST_BACKTRACE") == "1"
    assert gui.status_text == "CRASHED (exit code 101)"

    # Exit code 0 -> success_exit
    ok, gui = run_case(["run_gui.py", "--headless"], 0)
    assert ok is True
    assert gui.finished is True


def test_throughput_hist_is_bounded(monkeypatch, tmp_path):
    """Ensure throughput_hist is capped at MAX_THROUGHPUT_HIST on long runs."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(sys, "argv", ["run_gui.py", "--headless"])
    args = run_gui.parse_args()
    gui = run_gui.CursesGUI(stdscr=None, args=args)

    total_ticks = run_gui.MAX_THROUGHPUT_HIST + 50
    for i in range(1, total_ticks + 1):
        gui._handle_json_progress(
            {
                "event": "sieve_progress",
                "current_count": i,
                "total_primes": total_ticks,
                "prime": i * 2 + 1,
                "rate": float(i),
                "trial_only": i,
                "ecm_calls": 0,
                "factor_time_ms": 1,
            }
        )

    assert len(gui.throughput_hist) == run_gui.MAX_THROUGHPUT_HIST
    assert gui.throughput_hist[0] == 51.0
    assert gui.throughput_hist[-1] == float(total_ticks)


def test_trace_helpers_handle_ndjson_search_events(monkeypatch, tmp_path):
    """Verify _summarize_buffer and _trace_write_verification_result handle SearchEvent NDJSON."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(sys, "argv", ["run_gui.py", "--headless"])
    args = run_gui.parse_args()
    gui = run_gui.CursesGUI(stdscr=None, args=args)

    sieve_summary = run_gui.CursesGUI._summarize_buffer(
        [
            '{"event":"sieve_progress","current_count":128,"total_primes":1000,"prime":719,"rate":1200.0,"trial_only":120,"ecm_calls":8,"factor_time_ms":10}'
        ]
    )
    assert "1 progress ticks" in sieve_summary
    assert "sieve=128/1000" in sieve_summary
    assert "p=719" in sieve_summary

    dfs_summary = run_gui.CursesGUI._summarize_buffer(
        [
            '{"event":"status_update","c":1024,"total_weight_scaled":5000,"comp":500,"pr":10,"active_str":"3, 5","prefixes":1024,"ap":42}'
        ]
    )
    assert "1 progress ticks" in dfs_summary
    assert "prefixes=1024" in dfs_summary
    assert "ap=42" in dfs_summary

    import io

    buf = io.StringIO()
    done_line = (
        '{"event":"done","target_min_log10":35,"target_max_log10":37,"elapsed_ms":321,'
        '"exhaustive":false,"sieve_limit":250000,"max_exponent":4}'
    )
    gui._trace_write_verification_result(
        buf, "[2026-01-01 00:00:00]", done_line, 1.5, 0.5, 1.0
    )
    output = buf.getvalue()
    assert "SEARCH SUMMARY (NON-EXHAUSTIVE PROTOTYPE)" in output
    assert "Search Complete (Non-Exhaustive)" in output
    assert "10^35 < N < 10^37" in output


# ==============================================================================
# 5. Lean Overlay Rendering, Clamping & Scrolling Unit Tests
# ==============================================================================


class _FakeWindow:
    """Minimal curses window stub recording all addstr calls."""

    def __init__(self, height: int, width: int):
        self.height = height
        self.width = width
        self.writes: list[tuple[int, int, str, int]] = []
        self.cleared = False
        self.refreshed = False

    def getmaxyx(self):
        return (self.height, self.width)

    def erase(self):
        self.writes.clear()

    def clear(self):
        self.cleared = True

    def refresh(self):
        self.refreshed = True

    def addstr(self, y: int, x: int, text: str, attr: int = 0):
        self.writes.append((y, x, text, attr))


def _make_gui_with_window(monkeypatch, height: int, width: int):
    """Instantiate CursesGUI in headless mode and attach a fake curses window + color attrs."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    monkeypatch.setattr(sys, "argv", ["run_gui.py", "--headless"])
    args = run_gui.parse_args()

    gui = run_gui.CursesGUI(stdscr=None, args=args)
    win = _FakeWindow(height, width)
    gui.stdscr = win
    gui.C_GREEN = 1
    gui.C_YELLOW = 2
    gui.C_CYAN = 3
    gui.C_MAGENTA = 4
    gui.C_HEADER = 5
    gui.C_RED = 6
    gui.C_WHITE = 7
    gui.C_LABEL = 8
    gui.C_BOLD = 9
    gui.C_BLUE = 10
    return gui, win


def test_lean_overlay_status_mapping_and_empty_manifest(monkeypatch):
    """Verify proven, conjectural, verified, sorry, axiomatic, axiom, missing, and empty manifest rendering."""
    import curses

    sample_theorems = [
        ("thm_proven", "Engine/Proven.lean"),
        ("thm_conjectural", "Engine/Conjectural.lean"),
        ("thm_verified", "Engine/Verified.lean"),
        ("thm_sorry", "Engine/Sorry.lean"),
        ("thm_axiomatic", "Engine/Axiomatic.lean"),
        ("thm_axiom", "Engine/Axiom.lean"),
        ("thm_missing", "Engine/Missing.lean"),
    ]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", sample_theorems)

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.show_lean_overlay = True
    gui.lean_status.build_ok = True
    gui.lean_status.theorems = {
        "thm_proven": "proven",
        "thm_conjectural": "conjectural",
        "thm_verified": "verified",
        "thm_sorry": "sorry",
        "thm_axiomatic": "axiomatic",
        "thm_axiom": "axiom",
        "thm_missing": "missing",
    }

    gui._render()

    status_writes = {(text, attr) for (_, x, text, attr) in win.writes if x == 39}
    assert ("✓ proven", gui.C_GREEN) in status_writes
    assert ("✓ verified", gui.C_GREEN) in status_writes
    assert ("◇ conjectural", gui.C_CYAN) in status_writes
    assert ("⚠ sorry", gui.C_YELLOW | curses.A_BOLD) in status_writes
    assert ("✓ axiom", gui.C_BLUE) in status_writes
    assert ("△ axiom", gui.C_CYAN) in status_writes
    assert ("✗ missing", gui.C_RED) in status_writes
    assert all("unknown" not in text for (text, _) in status_writes)

    # Empty manifest should render fallback labels without errors
    gui.lean_status.theorems = {}
    gui._render()
    fallback_writes = [text for (_, x, text, _) in win.writes if x == 39]
    assert len(fallback_writes) == len(sample_theorems)
    assert all(text == "— unknown" for text in fallback_writes)


def test_lean_overlay_height_clamping_70x24_and_100x40(monkeypatch):
    """Verify overlay height clamping at 70x24 (compact) and 100x40 (standard)."""
    many_theorems = [(f"theorem_{i:02d}", f"Mod/T{i:02d}.lean") for i in range(40)]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", many_theorems)

    # Compact terminal: 70x24 -> compact 1-line header leaves 22 rows for overlay
    # (24 - 1 - 1 = 22 rows -> 15 theorems), main dashboard is skipped, footer at row 23.
    gui_compact, win_compact = _make_gui_with_window(monkeypatch, height=24, width=70)
    gui_compact.show_lean_overlay = True
    gui_compact.lean_status.theorems = {name: "proven" for name, _ in many_theorems}
    gui_compact._render()

    texts_compact = [text for (_, _, text, _) in win_compact.writes]
    assert any("[1-15/40]" in t for t in texts_compact)
    assert not any("Engine Dashboard" in t for t in texts_compact)
    assert any("Scroll" in t for (y, _, t, _) in win_compact.writes if y == 23)
    assert all(0 <= y < 24 for (y, _, _, _) in win_compact.writes)

    # Standard terminal: 100x40 -> overlay reserves 15 rows for main dashboard
    # (40 - 6 - 1 - 15 = 18 rows -> 11 theorems), main dashboard renders at row 24..38.
    gui_std, win_std = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui_std.show_lean_overlay = True
    gui_std.lean_status.theorems = {name: "proven" for name, _ in many_theorems}
    gui_std._render()

    texts_std = [text for (_, _, text, _) in win_std.writes]
    assert any("[1-11/40]" in t for t in texts_std)
    dashboard_rows = [y for (y, _, t, _) in win_std.writes if "Engine Dashboard" in t]
    assert dashboard_rows == [24]
    assert any("Scroll" in t for (y, _, t, _) in win_std.writes if y == 39)
    assert all(0 <= y < 40 for (y, _, _, _) in win_std.writes)


def test_lean_overlay_scroll_keys_and_bounds(monkeypatch):
    """Verify scroll keybindings, bounds clamping, toggle, resize, and empty theorem list."""
    import curses

    many_theorems = [(f"theorem_{i:02d}", f"Mod/T{i:02d}.lean") for i in range(30)]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", many_theorems)

    # At height=40, visible_rows = 11, max_offset = 30 - 11 = 19
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)

    # Scroll keys are ignored while overlay is closed
    gui._handle_key(curses.KEY_DOWN)
    gui._handle_key(ord("j"))
    assert gui.lean_scroll_offset == 0

    # Open overlay with 'l'
    gui._handle_key(ord("l"))
    assert gui.show_lean_overlay is True
    assert gui.lean_scroll_offset == 0

    # Down / j / Up / k
    gui._handle_key(curses.KEY_DOWN)
    assert gui.lean_scroll_offset == 1
    gui._handle_key(ord("j"))
    assert gui.lean_scroll_offset == 2
    gui._handle_key(curses.KEY_UP)
    assert gui.lean_scroll_offset == 1
    gui._handle_key(ord("k"))
    assert gui.lean_scroll_offset == 0

    # Clamp at 0 when scrolling above top
    gui._handle_key(curses.KEY_UP)
    gui._handle_key(curses.KEY_PPAGE)
    assert gui.lean_scroll_offset == 0

    # Page down and clamp at max_offset (19)
    gui._handle_key(curses.KEY_NPAGE)
    assert gui.lean_scroll_offset == 11
    gui._handle_key(curses.KEY_NPAGE)
    assert gui.lean_scroll_offset == 19

    # Render at bottom shows [20-30/30]
    gui._render()
    assert any("[20-30/30]" in t for (_, _, t, _) in win.writes)

    # Page up returns by 11
    gui._handle_key(curses.KEY_PPAGE)
    assert gui.lean_scroll_offset == 8

    # Resize to taller terminal (height=50 -> visible_rows=21 -> max_offset=9)
    # Set offset past new max and trigger KEY_RESIZE to verify re-clamping
    gui.lean_scroll_offset = 19
    win.height = 50
    gui._handle_key(curses.KEY_RESIZE)
    assert win.cleared is True
    assert gui.lean_scroll_offset == 9

    # Toggle off and on re-clamps if offset was out of range
    gui.lean_scroll_offset = 999
    gui._handle_key(ord("l"))
    assert gui.show_lean_overlay is False
    assert gui.lean_scroll_offset == 9

    # Empty theorem list renders cleanly with [0/0]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", [])
    gui.show_lean_overlay = True
    gui._render()
    assert gui.lean_scroll_offset == 0
    assert any("[0/0]" in t for (_, _, t, _) in win.writes)


# ==============================================================================
# 6. Event Stream Scrollback, Failure Retry & Pause/Resume Unit Tests
# ==============================================================================


def test_event_stream_log_scroll_keys_auto_follow_and_eviction(monkeypatch):
    """Verify Event Stream scroll keys, auto_follow toggling, title range, resize, and eviction."""
    import curses

    # At height=40, width=100 (no throughput_hist or bound_history):
    # y_bar=22, log_y=23, log_h=16, visible_rows=14.
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    assert gui.auto_follow is True
    assert gui.log_scroll_offset == 0
    assert gui._log_panel_visible_rows() == 14

    for i in range(30):
        gui._log(f"event-{i:02d}", "info")

    # Initial render auto-follows to the tail (lines 17..30) with plain title
    gui._render()
    assert gui.auto_follow is True
    assert gui.log_scroll_offset == 16
    texts = [t for (_, _, t, _) in win.writes]
    assert any(" Event Stream " in t for t in texts)
    assert any("event-29" in t for t in texts)
    assert not any("event-00" in t for t in texts)

    # Scroll up with KEY_UP and k -> disables auto_follow and shows line range
    gui._handle_key(curses.KEY_UP)
    assert gui.auto_follow is False
    assert gui.log_scroll_offset == 15
    gui._handle_key(ord("k"))
    assert gui.log_scroll_offset == 14

    gui._render()
    texts = [t for (_, _, t, _) in win.writes]
    assert any("Event Stream [15-28/30]" in t for t in texts)
    assert any("event-14" in t for t in texts)
    assert not any("event-29" in t for t in texts)

    # Page up reaches top and clamps at 0
    gui._handle_key(curses.KEY_PPAGE)
    assert gui.log_scroll_offset == 0
    gui._handle_key(curses.KEY_UP)
    assert gui.log_scroll_offset == 0

    # Down / j / PgDn move forward; reaching bottom re-enables auto_follow
    gui._handle_key(curses.KEY_DOWN)
    assert gui.log_scroll_offset == 1
    assert gui.auto_follow is False
    gui._handle_key(ord("j"))
    assert gui.log_scroll_offset == 2
    gui._handle_key(curses.KEY_NPAGE)
    assert gui.log_scroll_offset == 16
    assert gui.auto_follow is True

    # Scroll up then jump to bottom with KEY_END
    gui._handle_key(curses.KEY_PPAGE)
    assert gui.auto_follow is False
    gui._handle_key(curses.KEY_END)
    assert gui.auto_follow is True
    assert gui.log_scroll_offset == 16

    # Resize to taller window clamps scroll offset while scrolled back
    gui._handle_key(curses.KEY_UP)
    assert gui.auto_follow is False
    assert gui.log_scroll_offset == 15
    win.height = 50  # visible_rows becomes 24 -> max_offset = 6
    gui._handle_key(curses.KEY_RESIZE)
    assert win.cleared is True
    assert gui.log_scroll_offset == 6

    # Eviction at MAX_LOG_LINES decrements log_scroll_offset when auto_follow is False
    gui.log_lines = [
        ("00:00:00", f"line-{i}", "info") for i in range(run_gui.MAX_LOG_LINES)
    ]
    gui.auto_follow = False
    gui.log_scroll_offset = 10
    gui._log("overflow-line", "info")
    assert len(gui.log_lines) == run_gui.MAX_LOG_LINES
    assert gui.log_scroll_offset == 9


def test_failure_retry_vs_raise_bounds_and_footer_prompt(monkeypatch):
    """Verify r retries same bounds after failure, s/n raise bounds below ceiling, and failure footer renders."""
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.bound_min = 35
    gui.bound_max = 37
    assert gui.can_raise_bounds is True
    assert gui.last_run_success is None

    # Simulate failed engine run
    gui.last_run_success = False
    gui.run_state = run_gui.RunState.FAILED_ENGINE
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any(
        "Engine failed" in t
        and "r=Retry same bounds" in t
        and "s=Skip & raise bounds" in t
        for t in footer_writes
    )

    # 'r' enqueues RETRY (same bounds)
    gui._handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RETRY

    # 'n' and 's' enqueue RAISE_AND_RERUN
    gui._handle_key(ord("n"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN
    gui._handle_key(ord("s"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN

    # On COMPLETED, 'r' raises bounds and 'n' is ignored
    gui.last_run_success = True
    gui.run_state = run_gui.RunState.COMPLETED
    gui._handle_key(ord("n"))
    assert gui.action_queue.empty()
    gui._handle_key(ord("r"))
    assert gui.action_queue.get_nowait() == run_gui.PipelineAction.RAISE_AND_RERUN


def test_ceiling_footer_rendering_and_queued_worker_logs(monkeypatch):
    """At default ceiling bounds, footers omit raise prompts and worker logs render via queue."""
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    assert gui.bound_max == run_gui._MAX_EXP
    assert gui.can_raise_bounds is False

    # FAILED_ENGINE footer omits skip & raise bounds
    gui.run_state = run_gui.RunState.FAILED_ENGINE
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any(
        "Engine failed" in t
        and "r=Retry same bounds" in t
        and "q=Quit" in t
        and "s=Skip & raise bounds" not in t
        for t in footer_writes
    )

    # FAILED_LEAN footer omits skip & raise bounds
    gui.run_state = run_gui.RunState.FAILED_LEAN
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any(
        "Lean build failed" in t
        and "r=Retry same bounds" in t
        and "q=Quit" in t
        and "s=Skip & raise bounds" not in t
        for t in footer_writes
    )

    # COMPLETED footer reports ceiling reached and omits raise prompt
    gui.run_state = run_gui.RunState.COMPLETED
    gui._render()
    footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
    assert any(
        f"10^{run_gui._MAX_EXP}" in t
        and "q=Quit" in t
        and "raise bounds" not in t.lower()
        for t in footer_writes
    )

    # Worker logs from apply_action flow through queue -> _process_queue -> _render
    gui.log_lines.clear()
    assert (
        gui.apply_action(run_gui.PipelineAction.RAISE_AND_RERUN)
        == run_gui.ActionOutcome.STAY_IDLE
    )
    assert gui.apply_action(run_gui.PipelineAction.RETRY) == run_gui.ActionOutcome.RERUN
    assert list(gui.log_lines) == []

    gui._process_queue()
    gui._render()
    rendered_texts = [t for (_, _, t, _) in win.writes]
    assert any("Cannot raise bounds" in t for t in rendered_texts)
    assert any("Retrying bounds" in t for t in rendered_texts)


def test_pause_resume_signaling_badges_and_quit_while_paused(monkeypatch):
    """Verify p toggles SIGSTOP/SIGCONT, renders [PAUSED] badges, handles missing SIGSTOP/exited proc, and resumes before terminate on quit."""
    import signal
    import subprocess
    import time

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.run_state = run_gui.RunState.RUNNING_ENGINE

    # Spawn a real sleeping child process in its own process group
    proc = gui.process_runner.start(
        [sys.executable, "-c", "import time; time.sleep(60)"],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    assert proc is not None

    sent_signals: list[tuple[int, int]] = []
    orig_killpg = run_gui.os.killpg

    def spy_killpg(pgid, sig):
        sent_signals.append((pgid, sig))
        return orig_killpg(pgid, sig)

    monkeypatch.setattr("dashboard.lifecycle.os.killpg", spy_killpg)

    try:
        # Press 'p' to pause -> sends SIGSTOP and renders [PAUSED] in title & footer
        gui._handle_key(ord("p"))
        assert gui.paused is True
        assert gui.process_runner.paused is True
        assert any(sig == signal.SIGSTOP for _, sig in sent_signals)

        gui._render()
        texts = [t for (_, _, t, _) in win.writes]
        assert any("Engine Dashboard" in t and "[PAUSED]" in t for t in texts)
        footer_writes = [t for (y, _, t, _) in win.writes if y == 39]
        assert any("[PAUSED]" in t and "p=Resume" in t for t in footer_writes)

        # Press 'P' to resume -> sends SIGCONT and clears [PAUSED]
        gui._handle_key(ord("P"))
        assert gui.paused is False
        assert gui.process_runner.paused is False
        assert any(sig == signal.SIGCONT for _, sig in sent_signals)

        gui._render()
        texts = [t for (_, _, t, _) in win.writes]
        assert not any("[PAUSED]" in t for t in texts)

        # Pause again, then quit -> must send SIGCONT before SIGTERM so shutdown does not hang
        sent_signals.clear()
        gui._handle_key(ord("p"))
        assert gui.paused is True

        t0 = time.monotonic()
        gui._handle_key(ord("q"))
        gui.shutdown(grace_seconds=2.0)
        elapsed = time.monotonic() - t0

        assert elapsed < 2.0
        assert gui.paused is False
        assert gui.process_runner.active_process is None
        sigs_after_pause = [sig for _, sig in sent_signals]
        assert signal.SIGCONT in sigs_after_pause
        assert signal.SIGTERM in sigs_after_pause
        assert sigs_after_pause.index(signal.SIGCONT) < sigs_after_pause.index(
            signal.SIGTERM
        )
    finally:
        if proc.poll() is None:
            try:
                orig_killpg(proc.pid, signal.SIGCONT)
                orig_killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait(timeout=2.0)


def test_pause_resume_handles_missing_sigstop_and_process_lookup_error(monkeypatch):
    """Verify pause/resume degrades gracefully when SIGSTOP is unavailable or process already exited."""
    import signal

    gui, _ = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.run_state = run_gui.RunState.RUNNING_ENGINE

    # No active process -> toggle_pause is a no-op
    assert gui.toggle_pause() is False
    assert gui.paused is False

    # Missing SIGSTOP attribute -> no-op
    monkeypatch.delattr(signal, "SIGSTOP", raising=False)
    assert gui.toggle_pause() is False
    assert gui.process_runner.pause_active() is False


# ==============================================================================
# 7. Hardened Exit Codes, Anchored Paths, and Manifest Error Surfacing Tests
# ==============================================================================


def test_headless_main_exit_codes_for_success_lean_and_engine_failures(
    monkeypatch, tmp_path
):
    """Verify main() in --headless mode propagates 0, 1 (Lean), 2, 3, and crash exit codes."""

    def run_headless_scenario(
        lean_ok: bool, engine_code: int | None, raise_in_pipeline: bool = False
    ):
        monkeypatch.setattr(
            sys,
            "argv",
            [
                "run_gui.py",
                "--headless",
                "--allow-ephemeral-signing-key",
            ],
        )

        def fake_lake_build(self, _lean_project_dir, q):
            if raise_in_pipeline:
                raise RuntimeError("boom in pipeline")
            self.build_ok = lean_ok
            q.put(
                {"type": "lean_build", "sub": "OK"}
                if lean_ok
                else {"type": "lean_build", "sub": "FAIL", "reason": "1"}
            )

        def fake_scan(self):
            self.sorry_count = 0
            self.axiom_count = 0
            self.theorems = {"qpn_is_odd_square": "verified"}
            self.scan_ok = True
            self.scan_error = None

        def fake_run_engine(self, _release):
            self.last_engine_exit_code = engine_code
            return engine_code == 0

        monkeypatch.setattr(run_gui.LeanProofStatus, "run_lake_build", fake_lake_build)
        monkeypatch.setattr(run_gui.LeanProofStatus, "scan", fake_scan)
        monkeypatch.setattr(run_gui.CursesGUI, "_run_engine", fake_run_engine)
        monkeypatch.setattr(
            run_gui.CursesGUI,
            "_export_telemetry",
            lambda self: None,
        )

        try:
            run_gui.main()
            return 0
        except SystemExit as exc:
            return exc.code

    assert run_headless_scenario(lean_ok=True, engine_code=0) == 0
    assert run_headless_scenario(lean_ok=False, engine_code=None) == 1
    assert run_headless_scenario(lean_ok=True, engine_code=2) == 2
    assert run_headless_scenario(lean_ok=True, engine_code=3) == 3
    assert run_headless_scenario(lean_ok=True, engine_code=101) == 101
    assert run_headless_scenario(lean_ok=True, engine_code=-11) == 139
    assert (
        run_headless_scenario(lean_ok=True, engine_code=None, raise_in_pipeline=True)
        == 1
    )

    # Interactive mode still exits cleanly (returns None / code 0) even after a failed run
    monkeypatch.setattr(sys, "argv", ["run_gui.py", "--allow-ephemeral-signing-key"])
    monkeypatch.setattr(run_gui.curses, "wrapper", lambda fn: None)
    assert run_gui.main() is None


def test_lean_proof_status_scan_anchored_from_repo_root_and_relative_env(
    monkeypatch, tmp_path
):
    """LeanProofStatus.scan() loads ualbf-project/proof_manifest.json from repo root and honors relative UALBF_PROOF_MANIFEST."""
    repo_root = Path(__file__).parent.parent.parent
    monkeypatch.delenv("UALBF_PROOF_MANIFEST", raising=False)
    monkeypatch.chdir(repo_root)

    lps = run_gui.LeanProofStatus(str(repo_root / "ualbf-project" / "lean4-proofs"))
    lps.scan()
    assert lps.scan_ok is True
    assert lps.scan_error is None
    assert len(lps.theorems) > 0

    # Relative UALBF_PROOF_MANIFEST override remains functional
    sub = tmp_path / "custom"
    sub.mkdir()
    rel_manifest = sub / "my_manifest.json"
    rel_manifest.write_text(
        json.dumps(
            {
                "verified_logic_hash": "deadbeef",
                "theorems": [
                    {"name": "UALBF.QPN.demo_thm", "status": "proven", "checksum": "1"}
                ],
            }
        ),
        encoding="utf-8",
    )
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("UALBF_PROOF_MANIFEST", "custom/my_manifest.json")
    lps_rel = run_gui.LeanProofStatus(str(tmp_path))
    lps_rel.scan()
    assert lps_rel.scan_ok is True
    assert lps_rel.scan_error is None
    assert lps_rel.theorems == {"demo_thm": "proven"}


def test_lean_scan_failure_surfaces_in_queue_telemetry_and_ui(monkeypatch, tmp_path):
    """Invalid UALBF_PROOF_MANIFEST sets scan_ok=False, logs error, exports to telemetry.json, and renders in UI."""
    missing_manifest = tmp_path / "does_not_exist.json"
    monkeypatch.setenv("UALBF_PROOF_MANIFEST", str(missing_manifest))

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.script_dir = str(tmp_path)
    gui.lean_status.build_ok = True
    gui.lean_status.scan()

    assert gui.lean_status.scan_ok is False
    assert gui.lean_status.scan_error is not None
    assert "does_not_exist.json" in gui.lean_status.scan_error

    # Queue processing logs an error instead of a false-green check
    gui.queue.put(
        {
            "type": "lean_scan",
            "sorry": gui.lean_status.sorry_count,
            "axiom": gui.lean_status.axiom_count,
            "scan_ok": gui.lean_status.scan_ok,
            "scan_error": gui.lean_status.scan_error,
        }
    )
    gui._process_queue()
    assert any(
        level == "error" and "Lean scan failed" in text
        for _, text, level in gui.log_lines
    )
    assert not any(
        level == "success" and "Lean scan" in text for _, text, level in gui.log_lines
    )

    # Telemetry export includes scan_ok and scan_error
    gui._export_telemetry()
    telemetry_data = json.loads(
        (tmp_path / "telemetry.json").read_text(encoding="utf-8")
    )
    assert telemetry_data["lean_statuses"]["scan_ok"] is False
    assert "does_not_exist.json" in telemetry_data["lean_statuses"]["scan_error"]

    # Compact Lean status line surfaces manifest error in red
    gui.show_lean_overlay = False
    gui._render()
    compact_lines = [
        (text, attr) for (_, _, text, attr) in win.writes if "Lean [" in text
    ]
    assert any(
        "manifest error:" in text and attr == gui.C_RED for text, attr in compact_lines
    )

    # Lean overlay surfaces manifest error instead of silent unknown
    gui.show_lean_overlay = True
    gui._render()
    overlay_texts = [text for (_, _, text, _) in win.writes]
    assert any("Manifest Error" in t for t in overlay_texts)
    assert any("✗ load error" in t for t in overlay_texts)


def test_profile_json_and_telemetry_export_anchored_to_script_dir(
    monkeypatch, tmp_path
):
    """get_dashboard_telemetry_interval() and _export_telemetry() anchor to script_dir regardless of CWD."""
    fake_script_dir = tmp_path / "engine_dir"
    fake_script_dir.mkdir()
    other_cwd = tmp_path / "elsewhere"
    other_cwd.mkdir()

    (fake_script_dir / "profile.json").write_text(
        json.dumps({"dashboard_telemetry_interval_ms": 125}), encoding="utf-8"
    )
    (other_cwd / "profile.json").write_text(
        json.dumps({"dashboard_telemetry_interval_ms": 999}), encoding="utf-8"
    )

    monkeypatch.chdir(other_cwd)
    monkeypatch.setattr(run_gui, "_SCRIPT_DIR", str(fake_script_dir))
    assert run_gui.get_dashboard_telemetry_interval() == 125

    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    args = run_gui.parse_args(["--headless"])
    gui = run_gui.CursesGUI(stdscr=None, args=args)
    gui.script_dir = str(fake_script_dir)
    gui._export_telemetry()

    assert (fake_script_dir / "telemetry.json").exists()
    assert not (other_cwd / "telemetry.json").exists()


# ==============================================================================
# 7. DATA| Filtering, Batched Flushes, Capped Queue Draining & Deque Eviction
# ==============================================================================


def test_parse_line_for_ui_filters_data_lines():
    """_parse_line_for_ui returns None for DATA|COMP| and DATA|PREFIX| lines without queueing."""
    comp_line = "DATA|COMP|1000003|2|1.999999|3^2*5^2*1000003^2"
    prefix_line = "DATA|PREFIX|3|3^2*5^2*7^2"
    other_data_line = "DATA|OTHER|foo|bar"

    assert run_gui.CursesGUI._parse_line_for_ui(None, comp_line) is None
    assert run_gui.CursesGUI._parse_line_for_ui(None, prefix_line) is None
    assert run_gui.CursesGUI._parse_line_for_ui(None, other_data_line) is None

    # Non-DATA lines continue to parse normally
    unstructured = run_gui.CursesGUI._parse_line_for_ui(None, "plain status message")
    assert unstructured == {"type": "unstructured", "line": "plain status message"}


def test_run_engine_batches_flushes_and_preserves_output_on_data_burst(
    monkeypatch, tmp_path
):
    """_run_engine preserves byte-for-byte outputs on a DATA|COMP| burst with batched flushes."""
    from dashboard import pipeline as dashboard_pipeline

    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    args = run_gui.parse_args(["--headless"])
    gui = run_gui.CursesGUI(stdscr=None, args=args)
    gui.script_dir = str(tmp_path)

    # Fix timestamp for deterministic CSV comparison
    monkeypatch.setattr(
        dashboard_pipeline.time_utils,
        "get_current_timestamp",
        lambda fmt="[%Y-%m-%d %H:%M:%S]": (
            "[2026-01-01 00:00:00]" if "%Y" in fmt else "[00:00:00]"
        ),
    )

    burst_count = 600
    lines = [
        f"DATA|COMP|{1000 + i}|2|1.999|3^2*{1000 + i}^2\n" for i in range(burst_count)
    ]
    lines.append("DATA|PREFIX|2|3^2*5^2\n")
    lines.append("non-data-milestone\n")

    class _CountingFile:
        def __init__(self, wrapped, counts, key):
            self._wrapped = wrapped
            self._counts = counts
            self._key = key

        def write(self, data):
            return self._wrapped.write(data)

        def flush(self):
            self._counts[self._key] += 1
            return self._wrapped.flush()

        def close(self):
            return self._wrapped.close()

        def __getattr__(self, name):
            return getattr(self._wrapped, name)

    class _FakeStdout:
        def __init__(self, data_lines):
            self._iter = iter(data_lines)

        def readline(self):
            return next(self._iter, "")

        def close(self):
            pass

    class _FakeProc:
        def __init__(self, data_lines):
            self.stdout = _FakeStdout(data_lines)
            self.returncode = 0

        def wait(self):
            return 0

    flush_counts = {
        "execution_results.txt": 0,
        "run_output.log": 0,
        "engine_data_export.csv": 0,
    }
    orig_open = builtins.open

    def _counting_open(path, *a, **kw):
        f = orig_open(path, *a, **kw)
        if isinstance(path, str):
            name = os.path.basename(path)
            if name in flush_counts:
                return _CountingFile(f, flush_counts, name)
        return f

    monkeypatch.setattr(builtins, "open", _counting_open)
    monkeypatch.setattr(select, "select", lambda r, w, x, t=None: (r, [], []))
    monkeypatch.setattr(gui.process_runner, "start", lambda *a, **kw: _FakeProc(lines))
    monkeypatch.setattr(gui.process_runner, "clear", lambda *a, **kw: None)

    assert gui._run_engine(release=True) is True

    # DATA| lines must not enter the UI queue; only non-data-milestone + success_exit
    queued = []
    while not gui.queue.empty():
        queued.append(gui.queue.get_nowait())
    assert len(queued) == 2
    assert queued[0] == {"type": "unstructured", "line": "non-data-milestone"}
    assert queued[1] == {"type": "success_exit"}

    # Flush counts must be dramatically lower than the number of lines written
    for name, count in flush_counts.items():
        assert 1 <= count <= 10, f"Unexpected flush count for {name}: {count}"

    # Verify byte-for-byte output preservation across all three files
    logs_dir = tmp_path / "logs"
    expected_raw = "".join(lines)
    assert (logs_dir / "execution_results.txt").read_text(
        encoding="utf-8"
    ) == expected_raw
    assert (logs_dir / "run_output.log").read_text(encoding="utf-8") == expected_raw

    expected_csv_lines = [
        "timestamp,event_type,attribute1,attribute2,attribute3,factors\n"
    ]
    for i in range(burst_count):
        expected_csv_lines.append(
            f'[2026-01-01 00:00:00],COMP,{1000 + i},2,1.999,"3^2*{1000 + i}^2"\n'
        )
    expected_csv_lines.append('[2026-01-01 00:00:00],PREFIX,2,,,"3^2*5^2"\n')
    assert (logs_dir / "engine_data_export.csv").read_text(encoding="utf-8") == "".join(
        expected_csv_lines
    )


def test_run_engine_flushes_on_idle_timeout_and_stop_event(monkeypatch, tmp_path):
    """_run_engine flushes dirty output files on idle select timeout and on stop_event."""
    monkeypatch.setattr(run_gui.CursesGUI, "_run_pipeline", lambda self: None)
    monkeypatch.setattr(run_gui.CursesGUI, "_draw_loop", lambda self: None)
    args = run_gui.parse_args(["--headless"])
    gui = run_gui.CursesGUI(stdscr=None, args=args)
    gui.script_dir = str(tmp_path)

    # Emit 2 lines, then idle timeout, then 1 more line and set stop_event
    events = [
        ("line", "DATA|COMP|7|2|1.5|3^2*7^2\n"),
        ("line", "DATA|COMP|11|2|1.6|3^2*11^2\n"),
        ("idle", None),
        ("line", "DATA|COMP|13|2|1.7|3^2*13^2\n"),
        ("stop", None),
    ]
    event_idx = {"i": 0}
    flush_events = []

    class _CountingFile:
        def __init__(self, wrapped, name):
            self._wrapped = wrapped
            self._name = name

        def write(self, data):
            return self._wrapped.write(data)

        def flush(self):
            flush_events.append((event_idx["i"], self._name))
            return self._wrapped.flush()

        def close(self):
            return self._wrapped.close()

        def __getattr__(self, name):
            return getattr(self._wrapped, name)

    class _StepStdout:
        def __init__(self):
            self.pending = None

        def readline(self):
            line = self.pending
            self.pending = None
            return line or ""

        def close(self):
            pass

    stdout_stub = _StepStdout()

    class _FakeProc:
        stdout = stdout_stub
        returncode = 0

        def wait(self):
            return 0

    def _step_select(r, w, x, t=None):
        idx = event_idx["i"]
        if idx >= len(events):
            return (r, [], [])
        kind, payload = events[idx]
        event_idx["i"] += 1
        if kind == "line":
            stdout_stub.pending = payload
            return (r, [], [])
        if kind == "idle":
            return ([], [], [])
        gui.stop_event.set()
        return ([], [], [])

    orig_open = builtins.open
    tracked = {"execution_results.txt", "run_output.log", "engine_data_export.csv"}

    def _counting_open(path, *a, **kw):
        f = orig_open(path, *a, **kw)
        if isinstance(path, str) and os.path.basename(path) in tracked:
            return _CountingFile(f, os.path.basename(path))
        return f

    monkeypatch.setattr(builtins, "open", _counting_open)
    monkeypatch.setattr(select, "select", _step_select)
    monkeypatch.setattr(gui.process_runner, "start", lambda *a, **kw: _FakeProc())
    monkeypatch.setattr(gui.process_runner, "clear", lambda *a, **kw: None)
    monkeypatch.setattr(gui.process_runner, "terminate_active", lambda *a, **kw: None)

    assert gui._run_engine(release=True) is False

    # Idle timeout at step 3 must have flushed all three dirty files
    idle_flushed = {name for (step, name) in flush_events if step == 3}
    assert idle_flushed == tracked

    # Final buffered line before stop_event must also be persisted to disk
    logs_dir = tmp_path / "logs"
    exec_text = (logs_dir / "execution_results.txt").read_text(encoding="utf-8")
    assert "DATA|COMP|13|2|1.7|3^2*13^2\n" in exec_text
    csv_text = (logs_dir / "engine_data_export.csv").read_text(encoding="utf-8")
    assert "COMP,13,2,1.7" in csv_text


def test_process_queue_max_items_and_draw_loop_adaptive_timeout(monkeypatch):
    """_process_queue caps drained items when max_items is set and _draw_loop toggles timeout(0) for backlogs."""
    from dashboard import rendering as dashboard_rendering

    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    gui.log_lines.clear()

    for i in range(10):
        gui.queue.put({"type": "log", "text": f"msg-{i}", "level": "info"})

    assert gui._process_queue(max_items=4) == 4
    assert len(gui.log_lines) == 4
    assert gui.queue.qsize() == 6

    assert gui._process_queue(max_items=4) == 4
    assert len(gui.log_lines) == 8
    assert gui.queue.qsize() == 2

    # max_items=None drains remaining items completely
    assert gui._process_queue() == 2
    assert len(gui.log_lines) == 10
    assert gui.queue.empty()

    # Verify interactive _draw_loop uses timeout(0) while backlog exists and restores normal timeout
    gui.is_headless = False
    gui.log_lines.clear()
    monkeypatch.setattr(dashboard_rendering, "MAX_QUEUE_ITEMS_PER_TICK", 5)

    for i in range(12):
        gui.queue.put({"type": "log", "text": f"burst-{i}", "level": "info"})

    timeout_calls: list[int] = []
    ticks = {"count": 0}

    def _record_timeout(ms: int) -> None:
        timeout_calls.append(ms)

    def _fake_getch() -> int:
        ticks["count"] += 1
        if ticks["count"] >= 4:
            gui.stop_event.set()
        return -1

    win.timeout = _record_timeout
    win.getch = _fake_getch
    monkeypatch.setattr(gui, "_install_signal_handlers", lambda: None)
    monkeypatch.setattr(gui, "_restore_signal_handlers", lambda: None)
    monkeypatch.setattr(gui, "shutdown", lambda grace_seconds=0: None)

    dashboard_rendering.RenderMixin._draw_loop(gui)

    assert gui.queue.empty()
    assert len(gui.log_lines) == 12
    normal_ms = int(1000 / dashboard_rendering.REFRESH_HZ)
    assert timeout_calls == [0, normal_ms]


def test_deque_log_lines_eviction_rendering_and_list_compat(monkeypatch):
    """self.log_lines uses a bounded deque, adjusts scroll offset on eviction, and renders identically for deque and list."""
    gui, win = _make_gui_with_window(monkeypatch, height=40, width=100)
    assert isinstance(gui.log_lines, collections.deque)
    assert gui.log_lines.maxlen == run_gui.MAX_LOG_LINES

    # Fill deque to capacity
    for i in range(run_gui.MAX_LOG_LINES):
        gui._log(f"deque-line-{i:03d}", "info")
    assert len(gui.log_lines) == run_gui.MAX_LOG_LINES

    # Eviction with auto_follow=False decrements log_scroll_offset
    gui.auto_follow = False
    gui.log_scroll_offset = 10
    gui._log("deque-overflow-1", "info")
    assert len(gui.log_lines) == run_gui.MAX_LOG_LINES
    assert gui.log_scroll_offset == 9
    assert gui.log_lines[0][1] == "deque-line-001"
    assert gui.log_lines[-1][1] == "deque-overflow-1"

    # Render with deque
    gui._render()
    deque_writes = list(win.writes)
    assert any("deque-line-010" in text for (_, _, text, _) in deque_writes)

    # Assign equivalent list and verify identical rendering and list eviction fallback
    gui.log_lines = list(gui.log_lines)
    gui._render()
    list_writes = list(win.writes)
    assert list_writes == deque_writes

    gui._log("list-overflow-2", "info")
    assert len(gui.log_lines) == run_gui.MAX_LOG_LINES
    assert gui.log_scroll_offset == 8
    assert gui.log_lines[-1][1] == "list-overflow-2"


# ==============================================================================
# 8. Off-Screen Cell-Buffer Responsive Layout & Collision Tests
# ==============================================================================


class _CellBufferWindow:
    """2D character cell buffer simulating curses overwrite semantics."""

    def __init__(self, height: int, width: int):
        self.height = height
        self.width = width
        self.grid: list[list[str]] = [[" "] * width for _ in range(height)]
        self.cleared = False
        self.refreshed = False

    def getmaxyx(self):
        return (self.height, self.width)

    def erase(self):
        self.grid = [[" "] * self.width for _ in range(self.height)]

    def clear(self):
        self.cleared = True
        self.erase()

    def refresh(self):
        self.refreshed = True

    def addstr(self, y: int, x: int, text: str, attr: int = 0):
        del attr
        if y < 0 or y >= self.height:
            return
        for idx, ch in enumerate(text):
            col = x + idx
            if 0 <= col < self.width:
                self.grid[y][col] = ch

    def row_text(self, y: int) -> str:
        return "".join(self.grid[y])

    def lines(self) -> list[str]:
        return ["".join(row) for row in self.grid]


def _make_gui_with_cell_buffer(monkeypatch, height: int, width: int):
    gui, _ = _make_gui_with_window(monkeypatch, height=height, width=width)
    buf = _CellBufferWindow(height, width)
    gui.stdscr = buf
    return gui, buf


def _assert_box_vertical_borders_intact(
    buf: _CellBufferWindow, top_y: int, left_x: int, box_w: int, box_h: int
) -> None:
    right_x = left_x + box_w - 1
    assert buf.grid[top_y][left_x] == "╭"
    assert buf.grid[top_y][right_x] == "╮"
    assert buf.grid[top_y + box_h - 1][left_x] == "╰"
    assert buf.grid[top_y + box_h - 1][right_x] == "╯"
    for row_y in range(top_y + 1, top_y + box_h - 1):
        left_ch = buf.grid[row_y][left_x]
        right_ch = buf.grid[row_y][right_x]
        assert left_ch in ("│", "├"), f"Row {row_y} left border broken: {left_ch!r}"
        assert right_ch in ("│", "┤"), f"Row {row_y} right border broken: {right_ch!r}"


def test_cell_buffer_qp_found_borders_and_event_stream_across_viewports(monkeypatch):
    """Verify QP Found visibility, intact borders, and Event Stream math at 70x24..120x35."""
    viewports = [(24, 70), (24, 80), (28, 90), (40, 100), (35, 120)]
    long_scope = "p < 250000000, e <= 16 (non-exhaustive — extended prototype scope)"

    for height, width in viewports:
        for custom_scope in (None, long_scope):
            gui, buf = _make_gui_with_cell_buffer(
                monkeypatch, height=height, width=width
            )
            gui.qp_found = 7
            gui.processed_text = "999,888,777,666,555"
            gui.rate_text = "123,456,789/s"
            gui.status_text = (
                "Running Fused DFS Construction & Ray-Casting across 16 workers"
            )
            if custom_scope is not None:
                gui.search_scope_status = custom_scope
            gui.throughput_hist = [10.0, 20.0, 35.0, 50.0, 42.0]
            gui.bound_history = [(35, 37, "✓ Done", 12.0)]
            for i in range(25):
                gui._log(f"stream-entry-{i:02d}", "info")

            gui._render()
            layout = gui._compute_layout(height, width)
            assert layout.main_panel is not None
            assert layout.log_panel is not None

            # QP Found with its numeric value must be unobstructed in the final cell grid
            qp_row = buf.row_text(layout.main_panel.qp_found_y)
            assert "QP Found" in qp_row
            assert "7" in qp_row

            # Main box and Event Stream borders must be completely intact
            _assert_box_vertical_borders_intact(
                buf,
                layout.main_panel.y,
                layout.main_panel.x,
                layout.main_panel.w,
                layout.main_panel.h,
            )
            _assert_box_vertical_borders_intact(
                buf,
                layout.log_panel.y,
                layout.log_panel.x,
                layout.log_panel.w,
                layout.log_panel.h,
            )

            # Event Stream must have log_h >= 3 and rendered log lines matching _log_panel_visible_rows()
            assert layout.log_panel.h >= 3
            rendered_log_rows = sum(
                1
                for row_y in range(
                    layout.log_panel.y + 1,
                    layout.log_panel.y + layout.log_panel.h - 1,
                )
                if "stream-entry-" in buf.row_text(row_y)
            )
            assert rendered_log_rows >= 1
            assert rendered_log_rows == gui._log_panel_visible_rows()


def test_cell_buffer_lean_overlay_borders_intact_across_viewports(monkeypatch):
    """Verify Lean overlay borders remain intact at 70x24 and 100x40 with long theorem names."""
    long_theorems = [
        (
            f"very_long_theorem_identifier_number_{i:02d}_extra",
            f"UALBF/Mod/T{i:02d}.lean",
        )
        for i in range(25)
    ]
    monkeypatch.setattr(run_gui, "LEAN_THEOREMS", long_theorems)

    for height, width in ((24, 70), (24, 80), (40, 100)):
        gui, buf = _make_gui_with_cell_buffer(monkeypatch, height=height, width=width)
        gui.show_lean_overlay = True
        gui.lean_status.build_ok = True
        gui.lean_status.theorems = {name: "verified" for name, _ in long_theorems}
        gui.lean_status.verified_logic_hash = "deadbeef" * 8
        gui._render()

        layout = gui._compute_layout(height, width)
        assert layout.lean_overlay is not None
        _assert_box_vertical_borders_intact(
            buf,
            layout.lean_overlay.y,
            layout.lean_overlay.x,
            layout.lean_overlay.w,
            layout.lean_overlay.panel_h,
        )
        if layout.main_panel is not None:
            _assert_box_vertical_borders_intact(
                buf,
                layout.main_panel.y,
                layout.main_panel.x,
                layout.main_panel.w,
                layout.main_panel.h,
            )
        assert gui._log_panel_visible_rows() == 0


def test_cell_buffer_footer_clock_separation_all_run_states(monkeypatch):
    """At 70 and 80 columns across all RunStates, q=Quit and clock stay separated by >= 1 space."""
    monkeypatch.setattr(
        "dashboard.rendering.time_utils.get_current_timestamp",
        lambda fmt="%H:%M:%S": " 12:34:56 " if fmt.startswith(" ") else "12:34:56",
    )

    for width in (70, 80):
        for state in run_gui.RunState:
            for can_raise in (False, True):
                for paused in (False, True):
                    gui, buf = _make_gui_with_cell_buffer(
                        monkeypatch, height=24, width=width
                    )
                    gui.run_state = state
                    gui.paused = paused
                    if can_raise:
                        gui.bound_min = 35
                        gui.bound_max = 37
                    else:
                        gui.bound_max = run_gui._MAX_EXP
                    gui._render()

                    footer_row = buf.row_text(23)
                    clock_idx = footer_row.find("12:34:56")
                    assert clock_idx > 0, f"Clock missing in footer: {footer_row!r}"
                    assert footer_row[clock_idx - 1] == " "
                    if state != run_gui.RunState.SHUTTING_DOWN:
                        quit_idx = footer_row.find("q=Quit")
                        assert (
                            quit_idx != -1
                        ), f"q=Quit missing for {state} at w={width}: {footer_row!r}"
                        assert quit_idx + len("q=Quit") < clock_idx
                        assert " " in footer_row[quit_idx + len("q=Quit") : clock_idx]
