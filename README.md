# Unified Algebraic-Lattice Bipartition Framework (UALBF)

> **A formal-verification and high-performance-computation approach to the quasiperfect number problem.**

## Table of Contents

- [Overview](#overview)
- [Background: The Quasiperfect Number Problem](#background-the-quasiperfect-number-problem)
- [Key Results](#key-results)
- [Repository Structure](#repository-structure)
- [Architecture](#architecture)
- [Components](#components)
  - [Lean 4 Proof Library](#lean-4-proof-library)
  - [Rust Computational Engine](#rust-computational-engine)
  - [Terminal Dashboard (Python)](#terminal-dashboard-python)
  - [Research Paper (LaTeX)](#research-paper-latex)
- [Prerequisites](#prerequisites)
- [Local Building](#local-building)
- [Proof-Tree Certificate Quickstart](#proof-tree-certificate-quickstart)
- [Running](#running)
- [Testing](#testing)
- [Configuration](#configuration)
- [Mathematical Foundations](#mathematical-foundations)
- [Contributing](#contributing)
- [References](#references)

---

## Overview

UALBF (*Unified Algebraic-Lattice Bipartition Framework*) addresses a fundamental open problem in number theory: **do quasiperfect numbers exist?**

The framework fuses two traditionally separate concerns:

| Concern | Tool | Role |
|---|---|---|
| **Formal verification** | Lean 4 + Mathlib | Machine-checked mathematical proofs |
| **Search prototype** | Rust (Rayon, num-bigint) | Lock-free parallel search engine (coverage incomplete; see [Key Results](#key-results)) |
| **Cross-language bridge** | C FFI | Lean-verified hot-path arithmetic in the Rust engine |

Critical arithmetic routines—512-bit (`U512`) modular inverses and exact σ(p²ᵉ) evaluations—are compiled from Lean code and called at runtime by the Rust engine, and Lean bridge theorems relate them to the mathematical definitions. This covers those individual routines only: nothing proves that the search as a whole is complete.

---

## Background: The Quasiperfect Number Problem

A **quasiperfect number** (QPN) is a positive integer N satisfying

$$\sigma(N) = 2N + 1$$

where σ denotes the sum-of-divisors function. No such number has ever been found, yet none has been formally ruled out for all N.

Key historical constraints:
- **Cattaneo (1951):** Any QPN must be an *odd perfect square*.
- **Hagis & Cohen (1982):** Any QPN satisfies N > 10³⁵ and has at least 7 distinct prime factors.
- **Prasad & Sunitha (2017):** Any QPN with gcd(N, 15) = 1 has at least 15 distinct prime factors (*Notes on Number Theory and Discrete Mathematics* 23(3)).
- **Alekseyev (2026):** No QPN exists below 10⁴⁵ (arXiv:2601.17832).
- **Toyohara, Tao & Yao (2026):** Claim that every QPN has at least 8 distinct prime factors (arXiv:2608.02066). Treat this as conditional: their enumeration code is not public.

---

## Key Results

The Lean 4 library formally verifies the results below. The Rust search is an engineering prototype and does not establish any lower bound on N.

| Result | Description |
|---|---|
| **Search toward 10⁴³** | Target of the search engine, not an established result. Search bounds are configured dynamically in `bounds_manifest.json` (sieve_limit = 0 and max_exponent = 0 derive bounds from the target range and prefix stop threshold), but the engine remains a prototype: several pruning rules rest on unproven assumptions or only account for components in the engine's current list, and the exact ray-casting stage has not established exhaustive coverage. No lower bound on N is claimed |
| **Odd perfect square** | Mechanically proved in Lean 4: any QPN must be an odd perfect square |
| **Modulo-8 obstruction** | Formalized Legendre-Cattaneo filter: odd prime factors q of σ(N) satisfy q ≡ 1 or 3 (mod 8) |
| **ω(N) ≥ 15** | Prasad-Sunitha bound: any QPN with gcd(N, 15) = 1 has at least 15 distinct prime factors |
| **Abundancy bound** | N/φ(N) < 2.0442 (head-tail path) for QPNs coprime to 15 |
| **Zsigmondy decomposition** | Full 7-sub-lemma proof of Zsigmondy's theorem, 100% verified in Lean 4/Mathlib |
| **Bipartition congruence lemma** | `no_solution_no_qpn`: a suffix N_R with N_R · 2N_L ≢ −1 (mod σ(N_L)) cannot complete a QPN. This justifies discarding individual suffixes; it does not show that the engine enumerates every admissible suffix |

---

## Repository Structure

```
quasipolynomials/
└── ualbf-project/
    ├── Makefile                # Monorepo build orchestrator
    ├── TODO.md                 # Project status; open work lives in GitHub issues
    ├── lean4-proofs/           # Lean 4 formal proof library
    │   ├── UALBF.lean          # Root import file
    │   ├── lakefile.lean       # Lake build configuration
    │   ├── lean-toolchain      # Pinned Lean version (<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->)
    │   └── UALBF/
    │       ├── Basic.lean      # Layer 0: core definitions
    │       ├── FFI.lean        # C-linkage exports for Rust bridge
    │       ├── Pure/           # Layer 1: general math (no QPN hypothesis)
    │       ├── QPN/            # Layer 2: QPN-specific theory
    │       └── Engine/         # Layer 3: engine soundness proofs
    ├── rust-engine/            # Rust search engine
    │   ├── Cargo.toml
    │   ├── build.rs            # Links against Lean's compiled static library
    │   ├── run_gui.py          # Curses real-time monitoring dashboard
    │   ├── logs/               # Execution telemetry output
    │   └── src/
    │       ├── main.rs         # Entry point & parameter parsing
    │       ├── types.rs        # Shared integer type aliases
    │       ├── sieve.rs        # Phase 1: Legendre-Cattaneo global sieve
    │       ├── dfs_tree.rs     # Phase 2: prefix DFS construction
    │       ├── raycast.rs      # Phase 4: exact ray-casting
    │       ├── math_utils.rs   # Modular arithmetic, factorization, primality
    │       └── lean_ffi.rs     # Rust ↔ Lean C-FFI bridge
    └── paper/                  # Research paper (LaTeX)
        ├── main.tex
        ├── references.bib
        └── sections/
            ├── 01_introduction.tex
            ├── 02_math_and_formalization.tex
            ├── 03_bipartition_algorithm.tex
            ├── 04_verified_engine.tex
            ├── 05_results.tex
            └── 06_conclusion.tex
```

---

## Architecture

The Lean proof library is compiled *before* the Rust engine. The Rust `build.rs` script links against the resulting static library, making Lean-verified functions available as ordinary C symbols.

```
┌─────────────────────────────────────────────────────────┐
│                   UALBF Monorepo                        │
│                                                         │
│  ┌─────────────────────┐   lake build                  │
│  │  Lean 4 Proofs      │─────────────────────────┐     │
│  │  (UALBF lib)        │  → libualbf_engine.a     │     │
│  └─────────────────────┘                          ▼     │
│                           ┌──────────────────────────┐  │
│                           │  Rust Engine             │  │
│                           │  cargo build --release   │  │
│                           │                          │  │
│                           │  lean_ffi.rs  ──────────►│  │
│                           │  (C FFI calls at runtime)│  │
│                           └──────────────────────────┘  │
│                                       │                  │
│                                       ▼                  │
│                           ┌──────────────────────────┐  │
│                           │  run_gui.py              │  │
│                           │  (Curses Dashboard)      │  │
│                           └──────────────────────────┘  │
└─────────────────────────────────────────────────────────┘
```

### Search Pipeline

```mermaid
graph TD
    A[Start UALBF Engine] --> B[Phase 1: Legendre-Cattaneo Sieve]

    subgraph Phase 1
        B --> C{"Check σ(p²ᵉ)"}
        C -- "Has prime factor 5 or 7 mod 8" --> D[Prune Prime Power]
        C -- "Valid" --> E[Keep in Valid Components]
    end

    E --> F[Phase 2: Dynamic Prefix DFS]

    subgraph Phase 2
        F --> G[Multiply Components to build Prefix n_L]
        G --> H{"n_L >= Threshold?"}
        H -- No --> G
        H -- Yes --> I[Phase 4: Exact Ray Casting]
    end

    subgraph Phase 4
        I --> J[Compute Roots via Tonelli-Shanks]
        J --> L[Iterate c in 0..c_max]
        L --> M{"Passes Fast Modulo Sieve?"}
        M -- No --> L
        M -- Yes --> N{"σ Condition Met?"}
        N -- No --> L
        N -- Yes --> O{"Miller-Rabin Test"}
        O -- No --> L
        O -- Yes --> P(((QUASIPERFECT NUMBER FOUND)))
    end
```

---

## Components

### Lean 4 Proof Library

Located in `ualbf-project/lean4-proofs/`. Structured in four layers:

| Layer | Location | Purpose |
|---|---|---|
| **0 — Definitions** | `UALBF/Basic.lean` | `sigma`, `IsQuasiperfect`, `abundancy_index`, `ExactValuation`, `Bipartition` |
| **1 — Pure Math** | `UALBF/Pure/` | General number theory; no QPN hypothesis required |
| **2 — QPN Theory** | `UALBF/QPN/` | Domain-specific proofs requiring `IsQuasiperfect N` |
| **3 — Engine** | `UALBF/Engine/` | Soundness proofs for the Rust search algorithm |
| **FFI** | `UALBF/FFI.lean` | `@[export]` boolean defs callable from C/Rust |

**Pure layer files (`UALBF/Pure/`):**

| File | Content |
|---|---|
| `Arithmetic.lean` | Parity lemmas, modular arithmetic, prime factorization properties |
| `EulerProduct.lean` | Euler totient ratio decomposition: N/φ(N) = H(N) × C |
| `RationalBounds.lean` | Strict bounds on rational functions over primes; pure-ℚ proof of C < 36/35 |
| `Cyclotomic.lean` | Cyclotomic polynomials, LTE lemma, primitive root isolation |
| `CyclotomicAlgebra.lean` | Inductive sub-lemmas for cyclotomic expansions |
| `Zsigmondy.lean` | Full 7-sub-lemma proof of Zsigmondy's theorem |

**QPN layer files (`UALBF/QPN/`):**

| File | Content |
|---|---|
| `BasicProperties.lean` | σ(N) odd; QPN is an odd perfect square; double-square exclusion |
| `Obstruction.lean` | Legendre-Cattaneo modulo-8 filter formalization |
| `PrasadSunitha.lean` | ω(N) ≥ 15 for gcd(N, 15) = 1 |
| `AbundancyBound.lean` | N/φ(N) < 2.0442 integrated bound |

**Engine layer files (`UALBF/Engine/`):**

| File | Content |
|---|---|
| `Bipartition.lean` | σ multiplicativity over coprime prefix-suffix splits; `no_solution_no_qpn` |
| `SieveSoundness.lean` | Formal soundness of the exact valuation sieve |

---

### Rust Computational Engine

Located in `ualbf-project/rust-engine/`. Written in Rust 2021 edition using the Rayon data-parallelism library for lock-free multi-core execution.

**Key dependencies:**

| Crate | Purpose |
|---|---|
| `rayon` | Lock-free parallel iterators across all cores |
| `num-bigint` / `num-integer` / `num-traits` | Arbitrary-precision integer arithmetic |
| 'primal' | Fast prime enumeration |
| 'prime_factorization' | Rapid integer factorization |
| `crossbeam-channel` | Lock-free communication channels |

**Source modules:**

| File | Role |
|---|---|
| `main.rs` | Entry point; reads env config; orchestrates all phases |
| `types.rs` | `Uint` (`U512`) and `Int` (I512) 512-bit integer type aliases |
| `sieve.rs` | Phase 1: parallel Legendre-Cattaneo sieve over prime powers |
| `dfs_tree.rs` | Phase 2: lock-free DFS prefix construction with abundance pruning |
| `raycast.rs` | Phase 4: Tonelli-Shanks, Hensel lifting, CRT, Miller-Rabin |
| `math_utils.rs` | Modular inverse, σ computation, Pollard's ρ factorization |
| `lean_ffi.rs` | Runtime bridge to Lean 4 C-exported functions |

---

### Terminal Dashboard (Python)

`ualbf-project/rust-engine/run_gui.py` — a 'curses'-based real-time monitoring dashboard that:

- Orchestrates the full build pipeline (Lean → Rust)
- Streams live telemetry from all engine phases
- Displays per-phase progress bars, pruning stats, and FFI bridge status
- Scans Lean proof files to confirm key theorems are present

Requires Python 3 (standard library only).

---

### Research Paper (LaTeX)

Located in `ualbf-project/paper/`. The PDF is not committed, so it cannot fall out of date with the sources. The Core Nix Verification Gating job in CI builds it from the current sources and uploads it as the compiled-paper artifact of each run. On pushes to the main branch, the GitHub Pages workflow also publishes the interactive Astro research site and compiled paper PDF at [https://fderuiter.github.io/quasiperfect/](https://fderuiter.github.io/quasiperfect/) (direct PDF: [https://fderuiter.github.io/quasiperfect/main.pdf](https://fderuiter.github.io/quasiperfect/main.pdf)).

| Section | Content |
|---|---|
| Introduction | Problem statement, verification gap, contributions |
| Math & Formalization | Lean 4 proofs, cyclotomic theory, Zsigmondy decomposition |
| Bipartition Algorithm | Prefix-suffix DFS, bipartition congruence lemma |
| Verified Engine | Rust architecture, FFI bridge, overflow safety |
| Results | Search coverage to date and hardware telemetry |
| Conclusion | Outlook for deeper bounds |

Build the paper with:

```bash
cd ualbf-project/paper
make
```

---

## Prerequisites

| Tool | Version | Purpose |
|---|---|---|
| [Lean 4](https://leanprover.github.io/lean4/doc/setup.html) | <!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END --> (see `lean-toolchain`) | Proof compilation |
| [Lake](https://github.com/leanprover/lake) | Bundled with Lean | Lean build system |
| [Mathlib4](https://leanprover-community.github.io/install/project.html) | Latest (fetched via `lakefile.lean`) | Mathematical library |
| [Rust](https://www.rust-lang.org/tools/install) | 1.70+ (2021 edition) | Engine compilation |
| [Z3](https://github.com/Z3Prover/z3) | Development headers (`libz3-dev` / pkgs.z3.dev) | Native Z3 bindings (rust-engine/z3-sys) for non-Nix builds and Python subprocess tests |
| Python | 3.8+ | Dashboard script and verification tooling |
| LaTeX | TeX Live / MacTeX | Paper compilation (optional) |

Install the Rust toolchain:

```bash
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

---

## Nix Development Shell (Recommended)

To ensure maximum reproducibility and zero manual setup (resolving all system dependencies, Lean versions, and circular builds automatically), a native Nix flake environment is provided. This is the primary onboarding path for local workspaces.

1. **Enter the Nix development shell:**
   ```bash
   nix develop
   ```
   Entering `nix develop` inside a Git repository or worktree automatically installs the local pre-commit hook from `.pre-commit-config.yaml` (if not already installed).

---

## Local Building

> **Important:** Lean *must* be built before Rust because `cargo build` links against the static library produced by `lake build`.

**Build everything (recommended):**

```bash
cd ualbf-project
make
```

**Build Lean proofs only:**

```bash
cd ualbf-project
make lean
# or directly (fetch precompiled Mathlib binaries first to avoid rebuilding Mathlib from source):
cd ualbf-project/lean4-proofs && lake exe cache get && lake build
```

On the first local build, `make lean` automatically fetches precompiled Mathlib binaries before compiling. You can also run **make lean-cache** standalone or pass **SKIP_LEAN_CACHE** (set to 1) to skip cache fetching in offline environments.

**Build Rust engine only** (requires prior `make lean`):

```bash
cd ualbf-project
make rust
# or directly:
cd ualbf-project/rust-engine && cargo build --release
```

**Clean all build artifacts:**

```bash
cd ualbf-project
make clean
```

---

## Proof-Tree Certificate Quickstart

Standalone Lean-checked proof-tree certificates are the primary Trusted Computing Base (TCB)-minimizing verification path. In this workflow, the Rust search engine acts strictly as an untrusted certificate generator, and the compiled Lean 4 checker verifies the resulting proof tree directly—removing the Rust engine and the Lean-to-Rust FFI bridge from the TCB (see [ualbf-project/TCB.md](ualbf-project/TCB.md) for the full TCB breakdown).

**Build, emit, and verify in one command:**

```bash
cd ualbf-project
make proof-tree
```

By default, **make proof-tree** builds the Lean proofs, the Lean 4 checker binary, and the Rust engine, emits a proof-tree certificate for bound 1000 under the gitignored build directory, and verifies it via `verify_cert.py`.

**Customize the bound or output path:**

Override **PROOF_TREE_BOUND** (default: 1000) and **PROOF_TREE_OUT** (default: target/proof_tree_1000.json inside `ualbf-project/`):

```bash
cd ualbf-project
make proof-tree PROOF_TREE_BOUND=10000 PROOF_TREE_OUT=target/proof_tree_10000.json
```

**Run the underlying emission and verification steps directly:**

After building with `make` in `ualbf-project/`, you can invoke the Rust engine with **--emit-proof-tree** and verify the emitted JSON with `verify_cert.py` using **--proof-tree**:

```bash
cd ualbf-project
./target/release/ualbf_engine --emit-proof-tree 1000 target/proof_tree_1000.json
python3 verify_cert.py --proof-tree target/proof_tree_1000.json
```

---

## Running

### Via the Dashboard (recommended)

```bash
cd ualbf-project/rust-engine

# Default search: 10^37 < N < 10^43 (ephemeral key for local testing; use --signing-key-path for persistent keys)
python3 run_gui.py --allow-ephemeral-signing-key

# Custom range within manifest bounds (10^37..10^43; custom ranges skip certificate signing)
python3 run_gui.py --min 37 --max 40

# Bounded prime sieve (truncates search scope; skips certificate signing)
python3 run_gui.py --sieve-limit 100000

# Bounded even exponents (truncates search scope; skips certificate signing)
python3 run_gui.py --max-exponent 4

# Skip Lean proof rebuild (engine already built)
python3 run_gui.py --skip-lean-build --allow-ephemeral-signing-key

# Auto-increment bounds after a successful run (stops cleanly at manifest ceiling 10^43)
python3 run_gui.py --min 37 --max 39 --auto-raise

# Debug build (without --release)
python3 run_gui.py --debug --allow-ephemeral-signing-key
```

**Dashboard keybindings:**

| Key | Action |
|---|---|
| 'q' / 'Q' | Quit |
| 'r' | Raise bounds and re-run (after completion) |
| 'l' | Toggle Lean proof status overlay |

### Directly

```bash
cd ualbf-project/rust-engine
# Use --signing-key-path <path> (or UALBF_SIGNING_KEY_PATH) for persistent Ed25519 keys,
# or --allow-ephemeral-signing-key for local testing:
cargo run --release --features signing -- --allow-ephemeral-signing-key
```

---

## Testing

**Lean 4 proofs:**

```bash
cd ualbf-project/lean4-proofs
lake exe cache get
lake build
```

A successful build confirms all proofs are type-checked by the Lean kernel.

**Rust unit tests:**

```bash
cd ualbf-project
cargo test --workspace --release
```

**Pre-Commit Hooks (Fast Local Guardrails):**

Local pre-commit hooks (`.pre-commit-config.yaml`) use local system hooks so they run against your active environment (or `nix develop` shell) without remote hook fetches. Entering `nix develop` installs the Git hook automatically; outside Nix, install and run hooks with:

```bash
pre-commit install --install-hooks
pre-commit run --all-files
```

**Parallelized Quality & Style Checks:**

To run all Python specific checks and tests (including building `verification-lib`, literal checks, metadata verification, black, flake8, mypy, document verification, tuning guide validation, and pytest unit tests including all offline certificate verification tests in `tests/test_verify_cert.py` with coverage gating) locally:
```bash
cd ualbf-project
make check-python
```

*Note: Running `make check-python` executes unit tests that compile rust-engine/z3-sys as subprocesses and require native Z3 development headers (`libz3-dev` or pkgs.z3.dev), matching `pyproject.toml`.*

To run the core Rust and Lean quality checks locally (Rust `cargo fmt --check`, Clippy with warnings denied, cargo llvm-cov with an 80% function coverage threshold, `ualbf-project/scripts/check_lean_fmt.sh`, and `ualbf-project/scripts/check-code-quality.sh`):
```bash
cd ualbf-project
make check-core
```

To verify paper unit tests and LaTeX macro synchronization:
```bash
cd ualbf-project
make check-paper
```

To regenerate specifications, run the auditor, and confirm workspace cleanliness:
```bash
cd ualbf-project
make verify-sync
```

To run check-core, `make check-python`, and check-paper together:
```bash
cd ualbf-project
make check
```

**Nix Flake Checks (CI Gating Parity):**

```bash
NIX_ARCH="${NIX_ARCH:-x86_64-linux}"
nix build .#checks.${NIX_ARCH}.formatting
nix build .#checks.${NIX_ARCH}.warnings
nix build .#checks.${NIX_ARCH}.rust-literals
nix build .#checks.${NIX_ARCH}.latex-paper
```

The test suite covers:

| Module | What is tested |
|---|---|
| `math_utils::tests` | Modular inverse, CRT, composite modular arithmetic, primality edge cases |
| `sieve::tests` | Phase 1 parallel pruning of invalid σ configurations (5, 7 mod 8) |
| `dfs_tree::tests` | Subtree generation terminates correctly at threshold bounds |
| `raycast::tests` | Static subset prime generation for valuation illegality |

### macOS Local Testing & Platform Verification

Because the macOS automated CI runner has been deprecated to save resources and avoid environment drift issues, **all macOS-specific frameworks and Apple frameworks must be compiled and tested locally on macOS hardware before submitting code.**

#### Manual Verification Steps on macOS:

1. **Verify Rust Engine with Apple-specific components:**
   Ensure your local macOS compilation completes cleanly and target-specific frameworks link without warnings:
   ```bash
   cd ualbf-project
   make rust
   ```
   Or directly via cargo:
   ```bash
   cd ualbf-project/rust-engine
   cargo test --release
   ```

2. **Check Workspace Cleanliness:**
   Confirm that no platform-specific build artifacts are left untracked:
   ```bash
   cd ualbf-project
   make verify-sync
   ```

---

## Configuration

Note: The `bounds_manifest.json` file is the sole source of truth for the engine's search safety threshold bounds, including the OverflowKill threshold. The build script automatically synchronizes these configuration constants into both the Rust engine and the Lean verification environment.

The Rust engine and verification scripts read the following environment variables (synchronized from `env_manifest.json`):

<!-- ENV_TABLE_README_START -->
| Variable | Default | Status | Description |
|---|---|---|---|
| `LEAN_SYSROOT` | `null` | Active | Path to the mandatory Lean toolchain sysroot directory required for standard engine builds |
| `MOCK_LEAN` | `null` | Active | Bypasses external Lean binary invocation during tests by enabling mock verification |
| `UALBF_ALLOW_LOGIC_MISMATCH` | `null` | Active | Allows execution to proceed despite logic or manifest hash mismatch during certificate verification |
| `UALBF_ALLOW_MISSING_SOURCES` | `null` | Active | Allows certificate verification without requiring local Lean 4 proof source files |
| `UALBF_CERT_PATH` | `null` | Active | Custom path to the formal certificate JSON file for ingest and verification |
| `UALBF_CHECKPOINT_INTERVAL_SEC` | `30` | Active | Periodic checkpoint flush interval in seconds during standalone execution |
| `UALBF_CHECKPOINT_PATH` | `"checkpoint.json"` | Active | Path to the atomic JSON checkpoint file used for crash-safe standalone and controller resume |
| `UALBF_CLUSTER_TOKEN` | `""` | Active | Shared authentication token used for distributed controller and worker cluster RPCs |
| `UALBF_CONTROLLER_ADDR` | `"127.0.0.1:8080"` | Active | Network bind or target address for the distributed search controller |
| `UALBF_DETERMINISTIC_SEED` | `null` | Active | Optional deterministic RNG seed for reproducible trace sampling |
| `UALBF_ENABLE_TRACE` | `false` | Active | Enables pruning trace recording to trace.jsonl in unsigned standalone builds |
| `UALBF_HEARTBEAT_INTERVAL_SEC` | `5` | Active | Interval in seconds between distributed worker heartbeat messages |
| `UALBF_HEARTBEAT_TIMEOUT_SEC` | `15` | Active | Timeout in seconds before a silent distributed worker is considered lost |
| `UALBF_IN_STAGING_WORKSPACE` | `null` | Active | Flag indicating execution within a staging workspace for audit checks |
| `UALBF_MAX_CERT_SIZE_MB` | `10.0` | Active | Maximum allowed formal certificate file size in megabytes |
| `UALBF_MAX_EXPONENT` | `0` | Active | Maximum prime-power exponent considered in Phase 1 search space (0 = dynamically derived from target_bound) |
| `UALBF_MIN_RIGOR` | `0.0` | Active | Minimum acceptable rigor level ratio required during certificate verification |
| `UALBF_MODE` | `"standalone"` | Active | Execution mode for the Rust search engine (standalone, controller, or worker) |
| `UALBF_NO_RESUME` | `false` | Active | Disables automatic resume from an existing standalone checkpoint file and starts a fresh search |
| `UALBF_PREFIX_STOP_THRESHOLD` | `100000000000` | Active | DFS search threshold where prefix construction stops when n_L exceeds this value |
| `UALBF_PROOF_MANIFEST` | `null` | Active | Custom path to the proof manifest JSON file containing theorem verification checksums |
| `UALBF_PROOF_MODE` | `"axiomatic"` | Active | Proof enforcement mode for prime-factor lower bounds (pure or axiomatic) |
| `UALBF_SAMPLING_RATE` | `null` | Active | Optional sampling rate for probabilistic trace event recording |
| `UALBF_SIDECAR_PATH` | `"overflow_sidecar.log"` | Active | Path to the overflow sidecar log file hashed into the formal exhaustion certificate |
| `UALBF_SIDECAR_RHO_BUDGET` | `200000` | Active | Maximum Pollard's rho iterations per restart during bounded sidecar resolution |
| `UALBF_SIEVE_LIMIT` | `0` | Active | Number of primes evaluated in Phase 1 CRT tensor sieve (0 = dynamically derived from prefix_stop_threshold and target_bound) |
| `UALBF_SIGNING_KEY_PATH` | `null` | Active | Path to the persistent Ed25519 private signing key file (32 raw bytes or 64 hex characters) used to sign formal exhaustion certificates |
| `UALBF_SKIP_CERT` | `false` | Active | Explicitly opt out of formal Ed25519 certificate generation (allows running builds compiled with --no-default-features) |
| `UALBF_TARGET_MAX_LOG10` | `43` | Active | Upper bound log10 exponent for search space (N < 10^max) |
| `UALBF_TARGET_MIN_LOG10` | `37` | Active | Lower bound log10 exponent for search space (N > 10^min) |
| `UALBF_THREADS` | `null` | Active | Maximum number of Rayon worker threads for parallel search (null = use all available host cores) |
| `UALBF_TRIAL_DIVISION_LIMIT` | `10000000` | Active | Trial division search limit used when attempting small prime factor discovery during search branch expansion |
| `UALBF_TRUSTED_PUBLIC_KEY` | `null` | Active | Hex-encoded Ed25519 public key pinned for formal certificate signature verification |
| `UALBF_VERIFY_SIDECAR` | `null` | Active | Path to an existing overflow sidecar log file to verify offline before exiting |
| `ALLOW_UNVERIFIED_BUILD` | `null` | Deprecated | Deprecated bypass flag for unverified builds; execution is halted if detected |
| `UALBF_ALLOW_UNVERIFIED_GPU` | `false` | Deprecated | Deprecated legacy GPU sieve flag; unverified GPU paths have been removed and all calculations run on the CPU |
| `UALBF_DUMMY_PAPER_CI` | `null` | Deprecated | Deprecated bypass flag for CI paper macro generation; execution is halted if detected |
| `UALBF_ENABLE_DIAGNOSTICS` | `null` | Deprecated | Removed no-op diagnostics flag; rejected at engine startup if set |
| `UALBF_FP_RATE` | `null` | Deprecated | Removed no-op false-positive rate flag; rejected at engine startup if set |
| `UALBF_SKIP_VALIDATION` | `null` | Deprecated | Deprecated bypass flag for certificate validation; execution is halted if detected |
<!-- ENV_TABLE_README_END -->

Example:

```bash
UALBF_TARGET_MAX_LOG10=40 UALBF_SIEVE_LIMIT=100000 cargo run --release --features signing -- --allow-ephemeral-signing-key
```

---

## Mathematical Foundations

### Quasiperfect Numbers

N is quasiperfect if σ(N) = 2N + 1. In Lean 4:

```lean
def IsQuasiperfect (n : ℕ) : Prop := n > 0 ∧ sigma n = 2 * n + 1
```

### Bipartition Strategy

The search space is decomposed as N = N_L · N_R where gcd(N_L, N_R) = 1. By multiplicativity of σ:

$$\sigma(N) = \sigma(N_L) \cdot \sigma(N_R)$$

The Rust engine constructs prefixes N_L via DFS, then uses ray-casting to enumerate all possible suffixes N_R = z² satisfying the quasiperfect condition modulo σ(N_L).

### Ray-Casting (Phase 4)

Given a prefix (n_L, s_L = σ(n_L)), the target congruence for z² is:

$$z^2 \equiv -(2n_L)^{-1} \pmod{s_L}$$

The engine:
1. Computes modular roots via **Composite Tonelli-Shanks** (factoring s_L with Pollard's ρ, then lifting via Hensel's Lemma and combining via CRT).
2. Sieves candidates with an O(1) exact-valuation filter.
3. Applies **Miller-Rabin** primality testing before claiming a discovery.

### Legendre-Cattaneo Sieve (Phase 1)

For each prime power p²ᵉ, σ(p²ᵉ) is computed and fully factored. If any prime factor q of σ(p²ᵉ) satisfies q ≡ 5 or 7 (mod 8), the component is pruned — formally justified by `legendre_cattaneo_obstruction` in `UALBF/QPN/Obstruction.lean`.

---

## Contributing

Contributions to UALBF are welcome. Enter `nix develop` (which activates the `.pre-commit-config.yaml` Git hooks automatically) and see [AGENTS.md](AGENTS.md) for the full CI-parity checklist. Before opening a pull request, ensure:

- Fast pre-commit hooks pass (run pre-commit across all files via `.pre-commit-config.yaml`)
- Lean 4 proofs compile cleanly (`lake build`) and Rust workspace release tests pass (`cargo test`)
- Makefile quality gates pass (check-core, `make check-python`, check-paper, and `make verify-sync`)
- Nix flake checks pass (formatting, warnings, rust-literals, and latex-paper)

---

## References

- P. Cattaneo, *"Sui numeri quasiperfetti"*, Bollettino dell'Unione Matematica Italiana, 1951.
- P. Hagis Jr. & G. L. Cohen, *"Some results concerning quasiperfect numbers"*, Journal of the Australian Mathematical Society, 1982.
- V. Siva Rama Prasad & C. Sunitha, *"On quasiperfect numbers"*, Notes on Number Theory and Discrete Mathematics 23(3), 2017.
- M. A. Alekseyev, arXiv:2601.17832, 2026 (no quasiperfect number below 10⁴⁵).
- Toyohara, Tao & Yao, arXiv:2608.02066, 2026 (claims ω(N) ≥ 8; enumeration code not public).
- [Mathlib4 documentation](https://leanprover-community.github.io/mathlib4_docs/)
- [Lean 4 documentation](https://leanprover.github.io/lean4/doc/)
- See `ualbf-project/paper/references.bib` for the full bibliography.
<!-- GENERATED_HASH: 0334b23598b4e121b00bf03c47681c3f2924e045f520752c93f54239c278fc9e -->
