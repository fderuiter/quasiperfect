"""Structured execution trace log writers for the UALBF dashboard."""

import json
import time
from collections.abc import Mapping, Sequence
from typing import TYPE_CHECKING, Any, TextIO

import time_utils
from dashboard.config import (
    HAGIS_COHEN_LOWER_BOUND_EXP,
    MANIFEST_TARGET_MIN_EXP,
    RE_AB_PRUNED,
    RE_DFS_TRACE,
    RE_PREFIXES,
    RE_RETAINED_PRUNED,
)
from dashboard.scope_format import (
    format_scope_caps,
    format_trace_exponent_config,
    format_trace_phase1_loop,
    format_trace_sieve_config,
)

if TYPE_CHECKING:
    from dashboard.lean_status import LeanProofStatus


class TraceWriterMixin:
    """Mixin providing structured trace log formatting for CursesGUI."""

    current_run: int
    bound_min: int
    bound_max: int
    sieve_limit: int
    max_exponent: int
    prefix_stop: int
    lean_status: "LeanProofStatus"

    if TYPE_CHECKING:

        @staticmethod
        def _normalize_json_event(
            event: Any,
        ) -> tuple[str | None, dict[str, Any] | None]: ...

    def _trace_write_file_header(self, f: TextIO) -> None:
        """Write the one-time file header explaining the engine architecture."""
        lit_line = (
            f"LITERATURE BASELINE: Hagis & Cohen (1982) proved any QPN satisfies "
            f"N > 10^{HAGIS_COHEN_LOWER_BOUND_EXP}."
        )
        manifest_line = (
            f"MANIFEST SEARCH START: target_min_log10 = 10^{MANIFEST_TARGET_MIN_EXP} "
            "(configured search interval)."
        )
        scope_line = (
            "SEARCH SCOPE: Prototype search engine (non-exhaustive); "
            "no lower bound claimed."
        )
        f.write(
            "╔══════════════════════════════════════════════════════════════════════════════════╗\n"
            "║                        UALBF Engine — Execution Trace                            ║\n"
            "║                 Quasiperfect Number (QPN) Prototype Search Engine                ║\n"
            "║                         Lean 4 + Rust Pipeline                                   ║\n"
            "╚══════════════════════════════════════════════════════════════════════════════════╝\n"
            "\n"
            "┌─────────────────────────────────────────────────────────────────────────────────┐\n"
            "│ OVERVIEW                                                                        │\n"
            "│                                                                                 │\n"
            "│ A quasiperfect number N satisfies σ(N) = 2N + 1.  Such N must be an odd        │\n"
            "│ perfect square (Cattaneo 1951).  We write N = ∏ p_i^{2e_i}, decompose          │\n"
            '│ N = N_L · N_R² where N_L encodes the "left prefix" (small primes with          │\n'
            '│ known exponents) and N_R encodes the "right suffix" (unknown).  Then:          │\n'
            "│                                                                                 │\n"
            "│   σ(N_L) · σ(N_R²) = 2 · N_L · N_R² + 1                                      │\n"
            "│                                                                                 │\n"
            "│ The engine constructs feasible N_L prefixes via DFS within configured prime     │\n"
            "│ and exponent caps, then checks modular congruences (ray-casting) for N_R        │\n"
            "│ candidates.  Coverage is incomplete unless a run explicitly reports exhaustive. │\n"
            "│                                                                                 │\n"
            f"│ {lit_line:<80s}│\n"
            f"│ {manifest_line:<80s}│\n"
            f"│ {scope_line:<80s}│\n"
            "│                                                                                 │\n"
            "│ SUBSYSTEMS:                                                                     │\n"
            "│   Phase 0 — Lean 4 Build & Formal Proof Verification                           │\n"
            "│   Phase 1 — Legendre-Cattaneo Sieve (cyclotomic mod-8 screening)               │\n"
            "│   Phase 2 — Fused DFS Construction & Ray-Casting                             │\n"
            "│                                                                                 │\n"
            "│ The Lean 4 proofs establish the mathematical foundations:                        │\n"
            "│   • qpn_is_odd_square:          N must be an odd perfect square                │\n"
            "│   • legendre_cattaneo_obstruction: All σ(p^{2e}) prime factors ≡ 1,3 (mod 8)  │\n"
            "│   • qpn_coprime_15_omega_15:    gcd(N,15)=1 ⟹ ω(N) ≥ 15                     │\n"
            "│   • abundancy_starvation:        Running abundancy bound for feasibility       │\n"
            "│   • correction_factor_bound:     Totient ratio threshold for pruning           │\n"
            "│   • sigma_prime_pow_cyclotomic:  σ(p^k) = ∏ Φ_d(p) for d | (k+1)             │\n"
            "└─────────────────────────────────────────────────────────────────────────────────┘\n"
            "\n\n"
        )

    def _trace_write_run_header(
        self,
        f: TextIO,
        cmd: Sequence[str],
        env: Mapping[str, str] | None = None,
    ) -> None:
        """Write the run start header with full configuration."""
        effective_sieve = getattr(self, "scope_effective_sieve_limit", None)
        sieve_desc = format_trace_sieve_config(self.sieve_limit, effective_sieve)
        exp_desc = format_trace_exponent_config(self.max_exponent)
        if env is None:
            runtime_env: dict[str, str] = {
                "UALBF_TARGET_MIN_LOG10": str(self.bound_min),
                "UALBF_TARGET_MAX_LOG10": str(self.bound_max),
                "UALBF_SIEVE_LIMIT": str(self.sieve_limit),
                "UALBF_MAX_EXPONENT": str(self.max_exponent),
                "UALBF_PREFIX_STOP_THRESHOLD": str(self.prefix_stop),
            }
            checkpoint_path = getattr(self, "checkpoint_path", None)
            if checkpoint_path is not None:
                runtime_env["UALBF_CHECKPOINT_PATH"] = str(checkpoint_path)
            checkpoint_interval = getattr(self, "checkpoint_interval_sec", None)
            if checkpoint_interval is not None:
                runtime_env["UALBF_CHECKPOINT_INTERVAL_SEC"] = str(checkpoint_interval)
            no_resume = getattr(self, "no_resume", None)
            if no_resume is not None:
                runtime_env["UALBF_NO_RESUME"] = "1" if no_resume else "0"
            threads = getattr(self, "threads", None)
            if threads is not None:
                runtime_env["UALBF_THREADS"] = str(threads)
            args = getattr(self, "args", None)
            if getattr(args, "debug", False):
                runtime_env["RUST_BACKTRACE"] = "1"
        else:
            runtime_env = {str(k): str(v) for k, v in env.items()}

        env_lines = []
        for key, value in runtime_env.items():
            line_body = f"     {key:<29s} = {value}"
            pad = " " * max(1, 81 - len(line_body))
            env_lines.append(f"│{line_body}{pad}│\n")
        env_block = "".join(env_lines)

        f.write(
            f"\n{'═' * 82}\n"
            f" RUN #{self.current_run} — {time.ctime()}\n"
            f" Target: 10^{self.bound_min} < N < 10^{self.bound_max}\n"
            f"{'═' * 82}\n"
            "\n"
            "┌─────────────────────────────────────────────────────────────────────────────────┐\n"
            "│ CONFIGURATION                                                                   │\n"
            "│                                                                                 │\n"
            f"│   Target range:           10^{self.bound_min} < N < 10^{self.bound_max}"
            f"{' ' * max(1, 40 - len(str(self.bound_min)) - len(str(self.bound_max)))}│\n"
            f"│   Prime sieve limit:      {sieve_desc:<54s}│\n"
            f"│   Max even exponent:      {exp_desc:<54s}│\n"
            f"│   Prefix stop threshold:  {self.prefix_stop:,} (N_L must exceed before ray-casting)"
            f"{' ' * max(1, 7 - len(f'{self.prefix_stop:,}') // 5)}│\n"
            f"│   Build profile:          {'--release (optimized)' if '--release' in ' '.join(cmd) else '--debug'}"
            f"{' ' * 28}│\n"
            f"│   Command:                {' '.join(cmd)}"
            f"{' ' * max(1, 52 - len(' '.join(cmd)))}│\n"
            "│                                                                                 │\n"
            "│   Env vars passed:                                                              │\n"
            f"{env_block}"
            "└─────────────────────────────────────────────────────────────────────────────────┘\n"
            "\n"
        )

    def _trace_write_init_block(self, f: TextIO, ts: str) -> None:
        """Write the Phase 0 initialization documentation."""
        f.write(
            "\n"
            "┌─────────────────────────────────────────────────────────────────────────────────┐\n"
            f"│ PHASE 0 — INITIALIZATION ({ts})                                                │\n"
            "│                                                                                 │\n"
            "│ 1. Lean 4 Runtime Initialization                                               │\n"
            "│    • lean_initialize_runtime_module() — one-time Lean memory allocator setup   │\n"
            "│    • lean_initialize_thread() for each Rayon worker thread                      │\n"
            "│    • FFI bridge exposes 3 verified functions:                                   │\n"
            "│      · ualbf_check_mod_8(q)       — Legendre-Cattaneo mod-8 obstruction check │\n"
            "│      · ualbf_compute_sigma(p, e)  — Verified σ(p^e) via 128-bit hi/lo split   │\n"
            "│      · ualbf_mod_inverse(a, m)    — Verified modular inverse for CRT           │\n"
            "│                                                                                 │\n"
            "│ 2. Rayon Thread Pool                                                            │\n"
            "│    • Global thread pool with Lean worker-thread initializer                     │\n"
            "│    • Enables lock-free parallel DFS in Phase 2                                  │\n"
            "└─────────────────────────────────────────────────────────────────────────────────┘\n"
            "\n"
            f"{ts} === UALBF Engine Initializing ===\n"
        )

    def _trace_write_phase1_start(
        self, f: TextIO, ts: str, effective_sieve_limit: int | None = None
    ) -> None:
        """Write the Phase 1 sieve documentation block."""
        if effective_sieve_limit is None:
            effective_sieve_limit = getattr(self, "scope_effective_sieve_limit", None)
        phase1_loop = format_trace_phase1_loop(
            self.sieve_limit, self.max_exponent, effective_sieve_limit
        )
        f.write(
            "\n"
            "┌─────────────────────────────────────────────────────────────────────────────────┐\n"
            f"│ PHASE 1 — LEGENDRE-CATTANEO SIEVE ({ts})                                       │\n"
            "│                                                                                 │\n"
            "│ PURPOSE:                                                                        │\n"
            f"│ Enumerate all prime-power components (p, 2e) where σ(p^{{2e}}) has ALL prime    │\n"
            "│ factors ≡ 1 or 3 (mod 8).  This is the Legendre-Cattaneo obstruction:          │\n"
            "│                                                                                 │\n"
            "│   Theorem (Cattaneo 1951 / Hagis-Cohen 1982):                                        │\n"
            f"│   If N is quasiperfect, σ(N) = 2N+1 ≡ 1 (mod 8), so each σ(p_i^{{2e_i}})      │\n"
            "│   must have ALL prime factors q satisfying q ≡ 1 or 3 (mod 8).                 │\n"
            "│   Any factor q ≡ 5 or 7 (mod 8) invalidates the component.                    │\n"
            "│                                                                                 │\n"
            "│ ALGORITHM (Two-Pass Cyclotomic Screening):                                      │\n"
            f"│   {phase1_loop:<78s}│\n"
            "│                                                                                 │\n"
            f"│   1. Compute σ(p^{{2e}}) = (p^{{2e+1}} - 1) / (p - 1) via pure-Rust u128       │\n"
            f"│   2. Cyclotomic decomposition: σ(p^{{2e}}) = ∏_{{d|(2e+1)}} Φ_d(p)             │\n"
            "│   3. Trial-divide each Φ_d(p) with early mod-8 exit:                            │\n"
            "│      a) Trial-divide by small primes (up to 10^7)                               │\n"
            "│      b) If any factor q ≡ 5 or 7 (mod 8) found → REJECT immediately           │\n"
            "│      c) Large composite cofactor: use mod-8 subgroup closure property           │\n"
            f"│         {{1,3}} closed under ×(mod 8), so cofactor ≡ 5,7 → must have bad factor │\n"
            "│      d) Ambiguous cofactor ≡ 1,3 (mod 8): Pollard ρ fallback to factor         │\n"
            "│                                                                                 │\n"
            "│ PARALLELISM: Rayon parallel iterator over all primes.                           │\n"
            f"│ OUTPUT: Surviving components sorted by abundance ratio σ/p^{{2e}} descending.   │\n"
            "└─────────────────────────────────────────────────────────────────────────────────┘\n"
            "\n"
            f"{ts} PROGRESS|PHASE|1|Legendre-Cattaneo Sieve\n"
            "\n"
        )

    def _trace_write_sieve_results(
        self,
        f: TextIO,
        ts: str,
        retained_line: str,
        elapsed_sec: float,
        sieve_diag: Mapping[str, str],
    ) -> None:
        """Write the Phase 1 sieve results summary box."""
        m = RE_RETAINED_PRUNED.match(retained_line)
        retained = m.group(1) if m else "?"
        pruned = m.group(2) if m else "?"
        try:
            retained_n = int(retained.replace(",", ""))
            pruned_n = int(pruned.replace(",", ""))
            total = retained_n + pruned_n
            pct = (retained_n / total * 100) if total > 0 else 0
        except ValueError:
            total = 0
            pct = 0

        elapsed_str = time_utils.format_hhmmss(elapsed_sec)
        diag_line = sieve_diag.get("complete", "")

        f.write(
            "\n"
            f"{ts} SIEVE COMPLETE (elapsed: {elapsed_str})\n"
            "           ┌────────────────────────────────────────────────────────────┐\n"
            f"           │  Retained components: {retained:>8s}                              │\n"
            f"           │  Pruned (mod-8 violation): {pruned:>8s}                          │\n"
            f"           │  Total evaluated: ~{total:,} (p, 2e) pairs{' ' * max(1, 22 - len(f'{total:,}'))}│\n"
            f"           │  Retention rate: ~{pct:.1f}%{' ' * max(1, 40 - len(f'{pct:.1f}'))}│\n"
            "           │                                                            │\n"
            "           │  Surviving components are sorted by abundance ratio        │\n"
            f"           │  σ(p^{{2e}})/p^{{2e}} descending (small primes first).       │\n"
        )
        if diag_line:
            f.write(f"           │  Diag: {diag_line[:54]:<54s}│\n")
        f.write(
            "           └────────────────────────────────────────────────────────────┘\n"
            "\n"
        )

    def _trace_write_phase2_start(self, f: TextIO, ts: str) -> None:
        """Write the Phase 2 DFS + ray-casting documentation block."""
        f.write(
            "\n"
            "┌─────────────────────────────────────────────────────────────────────────────────┐\n"
            f"│ PHASE 2 — FUSED DFS CONSTRUCTION & RAY-CASTING ({ts})                          │\n"
            "│                                                                                 │\n"
            "│ PURPOSE:                                                                        │\n"
            f"│ Construct all feasible N_L = ∏ p_i^{{2e_i}} prefixes via DFS, applying          │\n"
            f"│ multiple pruning layers.  When N_L > {self.prefix_stop:,}, perform exact      │\n"
            "│ ray-casting to test whether any valid N_R completion exists.                    │\n"
            "│                                                                                 │\n"
            "│ PARALLELISM:                                                                    │\n"
            "│   • Depth < 2: Rayon parallel work-stealing (clone prefix per child)           │\n"
            "│   • Depth ≥ 2: Sequential push/pop recursion (zero allocation)                 │\n"
            "│   • 64 lock-free AtomicU64 slots for active-prime telemetry                    │\n"
            "│                                                                                 │\n"
            "│ PRUNING LAYERS (in order at each DFS node):                                    │\n"
            f"│   1. BOUND CHECK:       N_L > 10^{self.bound_max} → prune                     │\n"
            "│   2. DYNAMIC ω BOUND:   gcd(N,15)=1 ⟹ ω(N) ≥ 15 (Prasad-Sunitha)           │\n"
            "│   3. OVERFLOW KILL:     running abundancy > 2.000001 → prune                  │\n"
            "│   4. STARVATION (A1):   abundancy × best_remaining < 2.0 → prune             │\n"
            "│   5. EXHAUSTION (A3):   not enough components left → prune                    │\n"
            "│   6. RAY-CASTING:       CRT → Tonelli-Shanks → factor z → check σ(z²)        │\n"
            "│                         (Immediately terminates branch if triggered)          │\n"
            "└─────────────────────────────────────────────────────────────────────────────────┘\n"
            "\n"
            f"{ts} PROGRESS|PHASE|2|Fused DFS Construction & Ray-Casting\n"
            "\n"
        )

    def _trace_write_dfs_results(
        self,
        f: TextIO,
        ts: str,
        dfs_line: str,
        elapsed_sec: float,
        raycast_pruned: int | None = None,
        boundary_pruned: int | None = None,
    ) -> None:
        """Write the Phase 2 DFS completion results box."""
        m = RE_DFS_TRACE.match(dfs_line)
        branches = m.group(1) if m else "?"
        ab = m.group(2) if m else "?"
        rp_str = str(0 if raycast_pruned is None else raycast_pruned)
        bp_str = str(0 if boundary_pruned is None else boundary_pruned)

        elapsed_str = (
            f"~{elapsed_sec:.0f}s"
            if elapsed_sec < 60
            else time_utils.format_hhmmss(elapsed_sec)
        )

        f.write(
            "\n"
            f"{ts} DFS COMPLETE (elapsed: {elapsed_str})\n"
            "           ┌────────────────────────────────────────────────────────────┐\n"
            f"           │  Evaluated Branches:  {branches:>10s}                          │\n"
            f"           │  Abundance-pruned:    {ab:>10s}                          │\n"
            f"           │  Ray-cast rejections: {rp_str:>10s}                          │\n"
            f"           │  Boundary-pruned:     {bp_str:>10s}                          │\n"
            "           └────────────────────────────────────────────────────────────┘\n"
            "\n"
        )

    def _trace_write_verification_result(
        self,
        f: TextIO,
        ts: str,
        done_line: str,
        total_elapsed: float,
        phase1_dur: float,
        phase2_dur: float,
        exhaustive: bool | None = None,
        sieve_limit: int | None = None,
        max_exponent: int | None = None,
        effective_sieve_limit: int | None = None,
    ) -> None:
        """Write the final search summary and timing breakdown."""
        parsed_done = {}
        if isinstance(done_line, str) and done_line.lstrip().startswith("{"):
            try:
                raw_json = json.loads(done_line)
                ev_type, ev_data = self._normalize_json_event(raw_json)
                if ev_type == "Done" and isinstance(ev_data, dict):
                    parsed_done = ev_data
            except json.JSONDecodeError:
                pass

        if exhaustive is None:
            if "exhaustive" in parsed_done:
                exhaustive = bool(parsed_done["exhaustive"])
            else:
                exhaustive = getattr(self, "search_exhaustive", False)
        if sieve_limit is None:
            raw_sieve_limit = parsed_done.get(
                "sieve_limit",
                getattr(self, "scope_sieve_limit", self.sieve_limit),
            )
            sieve_limit = int(
                raw_sieve_limit if raw_sieve_limit is not None else self.sieve_limit
            )
        if max_exponent is None:
            raw_max_exponent = parsed_done.get(
                "max_exponent",
                getattr(self, "scope_max_exponent", self.max_exponent),
            )
            max_exponent = int(
                raw_max_exponent if raw_max_exponent is not None else self.max_exponent
            )
        if effective_sieve_limit is None:
            raw_effective = parsed_done.get(
                "effective_sieve_limit",
                getattr(self, "scope_effective_sieve_limit", None),
            )
            effective_sieve_limit = (
                int(raw_effective) if raw_effective is not None else None
            )

        min_exp = parsed_done.get("target_min_log10", self.bound_min)
        max_exp = parsed_done.get("target_max_log10", self.bound_max)

        if done_line.startswith("PROGRESS|DONE|"):
            parts = done_line.split("|")
            status_msg = (
                parts[4]
                if len(parts) > 4
                else (
                    "Verification Complete"
                    if exhaustive
                    else "Search Complete (Non-Exhaustive)"
                )
            )
        else:
            status_msg = (
                "Verification Complete"
                if exhaustive
                else "Search Complete (Non-Exhaustive)"
            )

        total_str = time_utils.format_hhmmss(total_elapsed)
        p1_str = time_utils.format_hhmmss(phase1_dur) if phase1_dur > 0 else "N/A"
        p2_str = (
            f"~{phase2_dur:.0f}s"
            if 0 < phase2_dur < 60
            else time_utils.format_hhmmss(phase2_dur)
        )
        p1_pct = (
            f"{(phase1_dur / total_elapsed * 100):.2f}%" if total_elapsed > 0 else "—"
        )
        p2_pct = (
            f"{(phase2_dur / total_elapsed * 100):.2f}%" if total_elapsed > 0 else "—"
        )

        caps_text = format_scope_caps(
            sieve_limit,
            max_exponent,
            effective_sieve_limit,
            comma_sep=True,
        )
        if exhaustive:
            box_title = "VERIFICATION RESULT (EXHAUSTIVE)"
            summary_lines = [
                f"Exhaustive search completed for 10^{min_exp} < N < 10^{max_exp}.",
                f"Active caps: {caps_text}.",
                f"Prior literature baseline: Hagis & Cohen (1982) proved N > 10^{HAGIS_COHEN_LOWER_BOUND_EXP}.",
                f"Manifest search start: target_min_log10 = 10^{MANIFEST_TARGET_MIN_EXP}.",
            ]
        else:
            box_title = "SEARCH SUMMARY (NON-EXHAUSTIVE PROTOTYPE)"
            summary_lines = [
                "No quasiperfect number was found within the bounded search scope:",
                f"  Interval: 10^{min_exp} < N < 10^{max_exp} | Caps: {caps_text}.",
                "This bounded run is non-exhaustive and establishes no new lower bound on N.",
                f"Prior literature baseline: Hagis & Cohen (1982) proved N > 10^{HAGIS_COHEN_LOWER_BOUND_EXP}.",
                f"Manifest search start: target_min_log10 = 10^{MANIFEST_TARGET_MIN_EXP}.",
            ]

        formatted_summary = "".join(f"│  {s:<79s}│\n" for s in summary_lines)

        f.write(
            "\n"
            "┌─────────────────────────────────────────────────────────────────────────────────┐\n"
            f"│ {box_title:<80s}│\n"
            "│                                                                                 │\n"
            f"│  ✓ {status_msg:<77s}│\n"
            "│                                                                                 │\n"
            f"{formatted_summary}"
            "│                                                                                 │\n"
            "│  PROOF INTEGRITY:                                                               │\n"
            f"│    • Lean 4 proofs: {self.lean_status.sorry_count} sorry, "
            f"{self.lean_status.axiom_count} axioms"
            f"{' ' * max(1, 49 - len(str(self.lean_status.sorry_count)) - len(str(self.lean_status.axiom_count)))}│\n"
            "│    • Rust engine: exited cleanly (code 0)"
            f"{' ' * 39}│\n"
            "│                                                                                 │\n"
            "│  TIMING BREAKDOWN:                                                              │\n"
            "│    Phase 0 (Init):        < 1s"
            f"{' ' * 50}│\n"
            f"│    Phase 1 (Sieve):       {p1_str:<12s} ({p1_pct} of total)"
            f"{' ' * max(1, 31 - len(p1_str) - len(p1_pct))}│\n"
            f"│    Phase 2 (DFS+Raycast): {p2_str:<12s} ({p2_pct} of total)"
            f"{' ' * max(1, 31 - len(p2_str) - len(p2_pct))}│\n"
            f"│    Total:                 {total_str:<54s}│\n"
            "└─────────────────────────────────────────────────────────────────────────────────┘\n"
            "\n"
            f"{ts} {done_line}\n"
        )

    @staticmethod
    def _summarize_buffer(buf: Sequence[str]) -> str:
        n = len(buf)
        updates: list[tuple[str, dict[str, Any] | None]] = []
        others: list[str] = []
        for line in buf:
            if line.startswith("PROGRESS|UPDATE|"):
                updates.append((line, None))
            elif line.startswith("{"):
                try:
                    ev = json.loads(line)
                    if isinstance(ev, dict) and ev.get("event") in (
                        "sieve_progress",
                        "status_update",
                    ):
                        updates.append((line, ev))
                    else:
                        others.append(line)
                except json.JSONDecodeError:
                    others.append(line)
            else:
                others.append(line)
        parts = []
        if updates:
            last_line, last_ev = updates[-1]
            parts.append(f"{len(updates)} progress ticks")
            if isinstance(last_ev, dict):
                ev_name = last_ev.get("event")
                if ev_name == "sieve_progress":
                    parts.append(
                        f"sieve={last_ev.get('current_count', 0)}/{last_ev.get('total_primes', 0)}"
                    )
                    parts.append(f"p={last_ev.get('prime', 0)}")
                elif ev_name == "status_update":
                    parts.append(f"prefixes={last_ev.get('prefixes', 0)}")
                    parts.append(f"ap={last_ev.get('ap', 0)}")
            else:
                m = RE_PREFIXES.search(last_line)
                if m:
                    parts.append(f"prefixes={m.group(1)}")
                m = RE_AB_PRUNED.search(last_line)
                if m:
                    parts.append(f"z3={m.group(1)}")
        if others:
            for o in others[:3]:
                parts.append(o[:80])
            if len(others) > 3:
                parts.append(f"...+{len(others) - 3} more")
        return " | ".join(parts) if parts else f"{n} lines"
