"""Engine telemetry parsing, queue dispatch, and JSON telemetry export."""

import contextlib
import json
import os
import queue
import tempfile
import time
from typing import TYPE_CHECKING, Any

import cert_util
from dashboard.config import (
    MAX_THROUGHPUT_HIST,
    PHASE_ICONS,
    RE_AB_PRUNED,
    RE_DFS_COMPLETE,
    RE_P_ACTIVE,
    RE_P_ACTIVE_TOTAL,
    RE_RETAINED_PRUNED,
    RE_TARGET_BOUND,
)
from dashboard.lifecycle import RunState
from dashboard.scope_format import format_done_scope_status, format_done_status


class TelemetryMixin:
    """Mixin providing engine line parsing, queue handling, and telemetry export."""

    queue: "queue.Queue[dict[str, Any]]"
    run_state: RunState
    qp_found: int
    overflow_count: int
    throughput_hist: list[float]
    bound_min: int
    bound_max: int
    sieve_limit: int
    max_exponent: int

    if TYPE_CHECKING:

        def _log(self, text: str, level: str = "info") -> None: ...
        def _format_scope_notice(
            self,
            sieve_limit: int,
            max_exponent: int,
            exhaustive: bool,
            effective_sieve_limit: int | None = None,
        ) -> str: ...
        def _format_scope_summary(self) -> str: ...

    def _parse_line_for_ui(
        self: "TelemetryMixin | None", line: str
    ) -> dict[str, Any] | None:
        if line.startswith("DATA|"):
            return None

        if line.startswith("PROGRESS|UPDATE|"):
            m_active = RE_P_ACTIVE.search(line)
            m_ab = RE_AB_PRUNED.search(line)
            active_str = m_active.group(1).strip() if m_active else ""
            if active_str:
                cnt = RE_P_ACTIVE_TOTAL.search(active_str)
                active_cnt = (
                    int(cnt.group(1))
                    if cnt
                    else len([x for x in active_str.split(",") if x.strip().isdigit()])
                )
            else:
                active_cnt = 0
            ab_pruned = int(m_ab.group(1).replace(",", "")) if m_ab else 0
            return {
                "type": "progress_update",
                "active_str": active_str,
                "active_cnt": active_cnt,
                "ab_pruned": ab_pruned,
            }

        if line.startswith("{"):
            try:
                payload = json.loads(line)
            except json.JSONDecodeError:
                payload = None
            if isinstance(payload, dict):
                event_tag = payload.get("event")
                if event_tag == "prefix" or "Prefix" in payload:
                    return None
                if event_tag in {
                    "search_scope",
                    "phase",
                    "sieve_progress",
                    "status_update",
                    "candidate",
                    "dfs_complete",
                    "d_f_s_complete",
                    "dfs_interrupted",
                    "d_f_s_interrupted",
                    "unresolved_candidate",
                    "telemetry_summary",
                    "done",
                    "overflow",
                } or any(
                    k in payload
                    for k in (
                        "SearchScope",
                        "Phase",
                        "SieveProgress",
                        "StatusUpdate",
                        "Candidate",
                        "DFSComplete",
                        "DFSInterrupted",
                        "UnresolvedCandidate",
                        "TelemetrySummary",
                        "Done",
                        "Overflow",
                    )
                ):
                    return {"type": "json_progress", "event": payload}

        if "=== UALBF Engine Initializing ===" in line:
            return {"type": "init"}

        m = RE_TARGET_BOUND.match(line)
        if m:
            return {"type": "target_bound", "min": m.group(1), "max": m.group(2)}

        if line.startswith("Sieve:"):
            return {"type": "sieve", "line": line}

        m = RE_RETAINED_PRUNED.match(line)
        if m:
            return {
                "type": "retained_pruned",
                "retained": m.group(1),
                "pruned": m.group(2),
            }

        m = RE_DFS_COMPLETE.match(line)
        if m:
            return {
                "type": "dfs_complete",
                "ab_pruned": int(m.group(1)),
                "z3": int(m.group(2)),
                "conflicts": int(m.group(3)),
            }

        if "QUASIPERFECT NUMBER FOUND" in line:
            return {"type": "qp_found", "line": line}

        if line.startswith("overflow:"):
            return {"type": "overflow"}

        return {"type": "unstructured", "line": line}

    def _process_queue(self, max_items: int | None = None) -> int:
        processed = 0
        while max_items is None or processed < max_items:
            try:
                msg = self.queue.get_nowait()
            except queue.Empty:
                break
            processed += 1

            if not isinstance(msg, dict):
                continue

            t = msg.get("type")

            if t == "success_exit":
                self._log("✓ Engine process exited gracefully.", "success")
                if self.run_state != RunState.SHUTTING_DOWN:
                    self.run_state = RunState.COMPLETED
            elif t == "config_error_exit":
                code = msg.get("code", "2")
                self._log(
                    f"✗ Engine configuration/CLI error — exit code {code}", "error"
                )
                self.status_text = f"CONFIG ERROR (exit code {code})"
                if self.run_state != RunState.SHUTTING_DOWN:
                    self.run_state = RunState.FAILED_ENGINE
            elif t == "manifest_error_exit":
                code = msg.get("code", "3")
                self._log(
                    f"✗ Engine proof manifest/verification error — exit code {code}",
                    "error",
                )
                self.status_text = f"MANIFEST ERROR (exit code {code})"
                if self.run_state != RunState.SHUTTING_DOWN:
                    self.run_state = RunState.FAILED_ENGINE
            elif t == "crash_exit":
                code = msg.get("code", "unknown")
                self._log(f"✗ Engine CRASHED — exit code {code}", "error")
                self.status_text = f"CRASHED (exit code {code})"
                if self.run_state != RunState.SHUTTING_DOWN:
                    self.run_state = RunState.FAILED_ENGINE
            elif t == "error":
                self._log(f"✗ {msg.get('msg', '')}", "error")
            elif t == "log":
                self._log(msg.get("text", ""), msg.get("level", "info"))
            elif t == "lean_build":
                sub = msg.get("sub")
                if sub == "START":
                    self.phase_num = "0"
                    self.phase_text = "📐 Phase 0: Lean 4 Build"
                    self.is_indeterminate = True
                    self.status_text = "Running lake build..."
                    self._log("📐 Starting Lean 4 build (lake build)...", "phase")
                elif sub == "OK":
                    self._log("✓ Lean 4 build succeeded", "success")
                    self.lean_initialized = True
                elif sub == "SKIPPED":
                    self._log("⏭ Lean build skipped (--skip-lean-build)", "phase")
                    self.lean_initialized = True
                elif sub == "FAIL":
                    reason = msg.get("reason", "unknown")
                    self._log(f"✗ Lean build FAILED: {reason}", "error")
                    self.status_text = f"Lean build FAILED ({reason})"
                    if self.run_state != RunState.SHUTTING_DOWN:
                        self.run_state = RunState.FAILED_LEAN
            elif t == "lean_log":
                text_log = msg.get("text", "")
                self.status_text = text_log[:120]
                lower_log = text_log.lower()
                if "error" in lower_log:
                    self._log(f"  {text_log[:100]}", "error")
                elif "warning" in lower_log or "Building" in text_log:
                    self._log(f"  {text_log[:100]}", "phase")
            elif t == "lean_scan":
                scan_ok = msg.get("scan_ok", True)
                scan_error = msg.get("scan_error")
                sorry_n = msg.get("sorry", 0)
                axiom_n = msg.get("axiom", 0)
                if scan_ok is False:
                    detail = scan_error or "unable to load proof_manifest.json"
                    self._log(f"✗ Lean scan failed: {detail}", "error")
                elif sorry_n > 0:
                    self._log(
                        f"⚠ Lean scan: {sorry_n} sorry, {axiom_n} axiom(s)", "phase"
                    )
                else:
                    self._log(f"✓ Lean scan: 0 sorry, {axiom_n} axiom(s)", "success")
            elif t == "progress_update":
                self.active_primes_str = msg.get("active_str", "")
                self.active_primes_cnt = msg.get("active_cnt", 0)
                self.abundance_pruned = msg.get("ab_pruned", 0)
            elif t == "json_progress":
                self._handle_json_progress(msg["event"])
            elif t == "init":
                self.lean_initialized = True
                self.status_text = "Engine initializing..."
                self._log("⚙ Engine process started", "phase")
            elif t == "target_bound":
                self.target_bound_min = msg["min"]
                self.target_bound_max = msg["max"]
                self.target_bound = f"10^{msg['min']} < N < 10^{msg['max']}"
                self._log(f"🎯 {self.target_bound}", "phase")
            elif t == "sieve":
                self._log(f"⚙ {msg['line']}", "info")
            elif t == "retained_pruned":
                self.retained_comps = msg["retained"]
                self.pruned_comps = msg["pruned"]
                self._log(
                    f"⚗  Sieve: {self.retained_comps} retained, {self.pruned_comps} pruned",
                    "phase",
                )
            elif t == "dfs_complete":
                self.abundance_pruned = msg["ab_pruned"]
                self.prune_hits = msg["z3"]
                self.conflicts_learned = msg["conflicts"]
                self._log(
                    f"🌳 DFS complete: ab_pruned={msg['ab_pruned']} z3={msg['z3']} conflicts={msg['conflicts']}",
                    "success",
                )
            elif t == "qp_found":
                self.qp_found += 1
                self._log(f"████ {msg['line']} ████", "qp")
            elif t == "overflow":
                self.overflow_count += 1
            elif t == "unstructured":
                self._log(msg["line"], "info")
        return processed

    @staticmethod
    def _normalize_json_event(
        event: Any,
    ) -> tuple[str | None, dict[str, Any] | None]:
        """Normalize snake_case tagged SearchEvent JSON and legacy externally-tagged dicts."""
        if not isinstance(event, dict):
            return None, None
        if "event" in event:
            tag_map = {
                "search_scope": "SearchScope",
                "phase": "Phase",
                "sieve_progress": "SieveProgress",
                "status_update": "StatusUpdate",
                "candidate": "Candidate",
                "dfs_complete": "DFSComplete",
                "d_f_s_complete": "DFSComplete",
                "dfs_interrupted": "DFSInterrupted",
                "d_f_s_interrupted": "DFSInterrupted",
                "unresolved_candidate": "UnresolvedCandidate",
                "telemetry_summary": "TelemetrySummary",
                "done": "Done",
                "overflow": "Overflow",
            }
            raw_event_name = event.get("event")
            return (
                tag_map.get(raw_event_name) if isinstance(raw_event_name, str) else None
            ), event
        for key in (
            "SearchScope",
            "Phase",
            "SieveProgress",
            "StatusUpdate",
            "Candidate",
            "DFSComplete",
            "DFSInterrupted",
            "UnresolvedCandidate",
            "TelemetrySummary",
            "Done",
            "Overflow",
        ):
            if key in event and isinstance(event[key], dict):
                return key, event[key]
        return None, None

    def _record_throughput(self, rate: float) -> None:
        if rate >= 0:
            self.throughput_hist.append(rate)
            if len(self.throughput_hist) > MAX_THROUGHPUT_HIST:
                del self.throughput_hist[:-MAX_THROUGHPUT_HIST]

    def _handle_json_progress(self, event: Any) -> None:
        event_type, data = self._normalize_json_event(event)
        if not event_type or not isinstance(data, dict):
            return

        if event_type == "SearchScope":
            self.target_bound_min = str(data.get("target_min_log10", self.bound_min))
            self.target_bound_max = str(data.get("target_max_log10", self.bound_max))
            self.target_bound = (
                f"10^{self.target_bound_min} < N < 10^{self.target_bound_max}"
            )
            raw_sieve_limit = data.get("sieve_limit", self.sieve_limit)
            raw_effective_sieve_limit = data.get("effective_sieve_limit")
            raw_max_exponent = data.get("max_exponent", self.max_exponent)
            self.scope_sieve_limit = int(
                raw_sieve_limit if raw_sieve_limit is not None else self.sieve_limit
            )
            self.scope_effective_sieve_limit = (
                int(raw_effective_sieve_limit)
                if raw_effective_sieve_limit is not None
                else None
            )
            self.scope_max_exponent = int(
                raw_max_exponent if raw_max_exponent is not None else self.max_exponent
            )
            self.search_exhaustive = bool(data.get("exhaustive", False))
            self.scope_notice = self._format_scope_notice(
                self.scope_sieve_limit,
                self.scope_max_exponent,
                self.search_exhaustive,
                self.scope_effective_sieve_limit,
            )
            self.search_scope_status = self._format_scope_summary()
            self._log(self.scope_notice, "phase")
        elif event_type == "Phase":
            self.phase_num = str(data.get("phase", "0"))
            phase_desc = str(data.get("name", ""))
            icon = PHASE_ICONS.get(self.phase_num, "⚙ ")
            self.phase_text = f"{icon} Phase {self.phase_num}: {phase_desc}"
            self.progress_pct = 0.0
            self.phase_start = time.time()
            self.eta_text = "Calculating..."
            self.rate_text = "—"
            self.processed_text = "0"
            self.is_indeterminate = False
            self._log(f"▶ Started Phase {self.phase_num}: {phase_desc}", "phase")
            if "All work units completed" in phase_desc:
                self.status_text = "Done"
        elif event_type == "SieveProgress":
            current_count = int(data.get("current_count", 0))
            total_primes = int(data.get("total_primes", 0))
            prime = int(data.get("prime", 0))
            rate = float(data.get("rate", 0.0))
            trial_only = int(data.get("trial_only", 0))
            ecm_calls = int(data.get("ecm_calls", 0))
            factor_time_ms = int(data.get("factor_time_ms", 0))

            if total_primes > 0:
                self.processed_text = f"{current_count:,} / {total_primes:,}"
                self.progress_pct = min(100.0, (current_count / total_primes) * 100.0)
            else:
                self.processed_text = f"{current_count:,}"

            if rate > 0.0:
                self.rate_text = f"{rate:,.0f} p/s"
                self._record_throughput(rate)
                if total_primes > current_count:
                    eta_secs = (total_primes - current_count) / rate
                    self.eta_text = cert_util.format_duration(eta_secs, style="short")
                elif total_primes > 0 and current_count >= total_primes:
                    self.eta_text = "0s"

            self.status_text = (
                f"p={prime:,} | trial={trial_only:,} ecm={ecm_calls:,} | "
                f"factor={factor_time_ms:,}ms"
            )
            self.active_primes_str = str(prime) if prime > 0 else "—"
            self.active_primes_cnt = 1 if prime > 0 else 0
        elif event_type == "StatusUpdate":
            c = int(data.get("c", 0))
            total_weight = int(data.get("total_weight_scaled", 0))
            comp = int(data.get("comp", 0))
            active_str = str(data.get("active_str", ""))
            prefixes = int(data.get("prefixes", c))
            ap = int(data.get("ap", 0))

            self.status_text = (
                f"P-Active: {active_str} | Prefixes: {prefixes:,} | AbPruned: {ap:,}"
            )
            self.processed_text = f"{c:,}"
            self.abundance_pruned = ap
            self.active_primes_str = active_str if active_str else "—"
            if active_str:
                cnt = RE_P_ACTIVE_TOTAL.search(active_str)
                self.active_primes_cnt = (
                    int(cnt.group(1))
                    if cnt
                    else len([x for x in active_str.split(",") if x.strip().isdigit()])
                )
            else:
                self.active_primes_cnt = 0

            elapsed = max(time.time() - self.phase_start, 1e-6)
            if self.phase_num == "2" and total_weight > 0:
                self.progress_pct = min(100.0, (comp / total_weight) * 100.0)
                if comp > 0:
                    weight_rate = comp / elapsed
                    rem = max(0, total_weight - comp)
                    eta_secs = rem / weight_rate
                    self.eta_text = cert_util.format_duration(eta_secs, style="short")
                else:
                    self.eta_text = "Calculating..."

            if c > 0:
                rate = c / elapsed
                self.rate_text = f"{rate:,.0f} p/s"
                self._record_throughput(rate)
        elif event_type == "Candidate":
            self.qp_found += 1
            factors_str = str(data.get("factors_str", ""))
            rem_str = str(data.get("rem_str", ""))
            length = data.get("len")
            details: list[str] = []
            if factors_str:
                details.append(f"factors={factors_str}")
            if rem_str:
                details.append(f"rem={rem_str}")
            if length is not None:
                details.append(f"len={length}")
            detail_str = f" ({', '.join(details)})" if details else ""
            self._log(f"████ QUASIPERFECT CANDIDATE FOUND{detail_str} ████", "qp")
        elif event_type == "DFSComplete":
            total_branches = int(data.get("total_branches", 0))
            ap = int(data.get("ap", 0))
            rp = int(data.get("rp", 0))
            bp = int(data.get("bp", 0))
            self.progress_pct = 100.0
            self.processed_text = f"{total_branches:,}"
            self.abundance_pruned = ap
            self.raycast_pruned = rp
            self.boundary_pruned = bp
            self.status_text = (
                f"DFS complete. Evaluated Branches: {total_branches} | "
                f"AbPruned: {ap} | RaycastPruned: {rp} | BoundaryPruned: {bp}"
            )
            self.eta_text = "0s"
            self._log(
                f"🌳 DFS complete: branches={total_branches:,} ab_pruned={ap:,} "
                f"raycast_pruned={rp:,} boundary_pruned={bp:,}",
                "success",
            )
        elif event_type == "DFSInterrupted":
            total_branches = int(data.get("total_branches", 0))
            ap = int(data.get("ap", 0))
            rp = int(data.get("rp", 0))
            bp = int(data.get("bp", 0))
            math_interruptions = int(data.get("math_interruptions", 0))
            error_metadata = str(data.get("error_metadata", ""))
            meta_suffix = f" — {error_metadata}" if error_metadata else ""
            self.status_text = f"DFS interrupted (math_interruptions={math_interruptions}){meta_suffix}"
            self._log(
                f"✗ DFS interrupted: branches={total_branches:,} ab_pruned={ap:,} "
                f"raycast_pruned={rp:,} boundary_pruned={bp:,} "
                f"math_interruptions={math_interruptions:,}{meta_suffix}",
                "error",
            )
        elif event_type == "UnresolvedCandidate":
            n_l = str(data.get("n_l", ""))
            z = str(data.get("z", ""))
            required_s_r = str(data.get("required_s_r", ""))
            reason = str(data.get("reason", ""))
            self._log(
                f"⚠ Unresolved candidate: N_L={n_l} z={z} "
                f"required_s_r={required_s_r} reason={reason}",
                "error",
            )
        elif event_type == "TelemetrySummary":
            total_branches = int(data.get("total_branches", 0))
            ap = int(data.get("abundance_pruned", 0))
            rp = int(data.get("raycast_pruned", 0))
            bp = int(data.get("boundary_pruned", 0))
            math_interruptions = int(data.get("math_interruptions", 0))
            self.progress_pct = 100.0
            self.processed_text = f"{total_branches:,}"
            self.abundance_pruned = ap
            self.raycast_pruned = rp
            self.boundary_pruned = bp
            self.status_text = (
                f"DFS complete. Evaluated Branches: {total_branches} | "
                f"AbPruned: {ap} | RaycastPruned: {rp} | BoundaryPruned: {bp}"
            )
            self.eta_text = "0s"
            if math_interruptions > 0:
                self._log(
                    f"⚠ Telemetry summary: branches={total_branches:,} ab_pruned={ap:,} "
                    f"raycast_pruned={rp:,} boundary_pruned={bp:,} "
                    f"math_interruptions={math_interruptions:,}",
                    "error",
                )
            else:
                self._log(
                    f"🌳 Telemetry summary: branches={total_branches:,} ab_pruned={ap:,} "
                    f"raycast_pruned={rp:,} boundary_pruned={bp:,}",
                    "success",
                )
        elif event_type == "Done":
            exhaustive = bool(data.get("exhaustive", False))
            self.search_exhaustive = exhaustive
            if "sieve_limit" in data:
                self.scope_sieve_limit = int(data["sieve_limit"])
            if (
                "effective_sieve_limit" in data
                and data["effective_sieve_limit"] is not None
            ):
                self.scope_effective_sieve_limit = int(data["effective_sieve_limit"])
            if "max_exponent" in data:
                self.scope_max_exponent = int(data["max_exponent"])
            effective_sieve_limit = getattr(self, "scope_effective_sieve_limit", None)
            self.scope_notice = self._format_scope_notice(
                self.scope_sieve_limit,
                self.scope_max_exponent,
                self.search_exhaustive,
                effective_sieve_limit,
            )
            self.progress_pct = 100.0
            self.phase_num = "4"
            if exhaustive:
                self.phase_text = "✓ Phase 4: Verification Complete"
            else:
                self.phase_text = "✓ Phase 4: Search Complete (Non-Exhaustive)"
            self.status_text = format_done_status(
                data["target_min_log10"],
                data["target_max_log10"],
                data["elapsed_ms"],
                self.scope_sieve_limit,
                self.scope_max_exponent,
                exhaustive,
                effective_sieve_limit,
            )
            self.search_scope_status = format_done_scope_status(
                data["target_min_log10"],
                data["target_max_log10"],
                exhaustive,
            )
            self.eta_text = "Done"
            self.is_indeterminate = False
            self.engine_done = True
        elif event_type == "Overflow":
            self.overflow_count += 1

    def _export_telemetry(self) -> None:
        sieve_limit = getattr(self, "scope_sieve_limit", self.sieve_limit)
        effective_sieve_limit = getattr(self, "scope_effective_sieve_limit", None)
        max_exponent = getattr(self, "scope_max_exponent", self.max_exponent)
        exhaustive = getattr(self, "search_exhaustive", False)

        search_scope: dict[str, Any] = {
            "sieve_limit": sieve_limit,
            "max_exponent": max_exponent,
            "exhaustive": exhaustive,
        }
        if effective_sieve_limit is not None:
            search_scope["effective_sieve_limit"] = effective_sieve_limit

        telemetry: dict[str, Any] = {
            "candidate_rate": getattr(self, "rate_text", "—"),
            "progress_percentage": getattr(self, "progress_pct", 0.0),
            "eta": getattr(self, "eta_text", "—"),
            "target_bounds": getattr(self, "target_bound", "—"),
            "qp_found": getattr(self, "qp_found", 0),
            "exhaustive": exhaustive,
            "sieve_limit": sieve_limit,
            "max_exponent": max_exponent,
            "search_scope": search_scope,
            "pruning": {
                "abundance_pruned": getattr(self, "abundance_pruned", 0),
                "raycast_pruned": getattr(self, "raycast_pruned", 0),
                "boundary_pruned": getattr(self, "boundary_pruned", 0),
                "overflow_count": getattr(self, "overflow_count", 0),
            },
            "lean_statuses": {
                "sorry_count": (
                    self.lean_status.sorry_count if hasattr(self, "lean_status") else 0
                ),
                "axiom_count": (
                    self.lean_status.axiom_count if hasattr(self, "lean_status") else 0
                ),
                "build_ok": (
                    self.lean_status.build_ok if hasattr(self, "lean_status") else None
                ),
                "scan_ok": (
                    getattr(self.lean_status, "scan_ok", None)
                    if hasattr(self, "lean_status")
                    else None
                ),
                "scan_error": (
                    getattr(self.lean_status, "scan_error", None)
                    if hasattr(self, "lean_status")
                    else None
                ),
            },
        }
        if effective_sieve_limit is not None:
            telemetry["effective_sieve_limit"] = effective_sieve_limit
        output_dir = getattr(self, "script_dir", "")
        telemetry_path = (
            os.path.join(output_dir, "telemetry.json")
            if output_dir
            else "telemetry.json"
        )
        tmp_path = None
        try:
            telemetry_abs = os.path.abspath(telemetry_path)
            telemetry_dir = os.path.dirname(telemetry_abs)
            os.makedirs(telemetry_dir, exist_ok=True)
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                dir=telemetry_dir,
                prefix=".telemetry.",
                suffix=".tmp",
                delete=False,
            ) as tmp_file:
                tmp_path = tmp_file.name
                json.dump(telemetry, tmp_file, indent=2)
                tmp_file.flush()
                os.fsync(tmp_file.fileno())
            os.replace(tmp_path, telemetry_abs)
        except Exception:
            if tmp_path and os.path.exists(tmp_path):
                with contextlib.suppress(OSError):
                    os.unlink(tmp_path)
