<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/hero-mark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/hero-mark.svg">
    <img alt="UALBF Unified Algebraic-Lattice Bipartition Framework mark" src="docs/assets/hero-mark.svg" width="540">
  </picture>

  <h1>Unified Algebraic-Lattice Bipartition Framework (UALBF)</h1>

  <p>Machine-checked Lean 4 proofs, sharded certificates, and computational search for quasiperfect numbers.</p>

  <p>
    <a href="https://github.com/fderuiter/quasiperfect/actions/workflows/ci.yml">
      <img alt="CI status" src="https://github.com/fderuiter/quasiperfect/actions/workflows/ci.yml/badge.svg">
    </a>
    <a href="https://fderuiter.github.io/quasiperfect/">
      <img alt="GitHub Pages status" src="https://github.com/fderuiter/quasiperfect/actions/workflows/pages.yml/badge.svg">
    </a>
    <a href="ualbf-project/lean4-proofs/lean-toolchain">
      <img alt="Lean 4 v4.30.0" src="https://img.shields.io/badge/Lean%204-v4.30.0-1d4ed8">
    </a>
    <a href="LICENSE">
      <img alt="MIT License" src="https://img.shields.io/badge/License-MIT-16a34a">
    </a>
  </p>

  <p>
    <a href="#quick-start">Quick Start</a> ·
    <a href="#features">Features</a> ·
    <a href="#architecture">Architecture</a> ·
    <a href="#verified-bounds-and-proofs">Proofs</a> ·
    <a href="#governance-and-contributing">Contributing</a>
  </p>
</div>

---

<p align="center">
  <a href="https://fderuiter.github.io/quasiperfect/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="docs/assets/site-overview-dark.png">
      <source media="(prefers-color-scheme: light)" srcset="docs/assets/site-overview-light.png">
      <img alt="UALBF interactive research site overview showing 1812 proven Lean 4 theorems, 40 conjectural theorems, 255 proof files, and omega(N) >= 16" src="docs/assets/site-overview-light.png" width="100%">
    </picture>
  </a>
</p>

## Features

A **quasiperfect number** (QPN) is a positive integer $N$ satisfying $\sigma(N) = 2N + 1$, where $\sigma$ is the sum-of-divisors function. No quasiperfect number is known, and no proof rules out all $N$. UALBF combines a Lean 4 proof library (<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->), untrusted Rust and Python certificate producers, a LaTeX paper, and a static Astro research site.

<table>
  <tr>
    <td width="50%" valign="top">
      <picture>
        <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bento-proofs-dark.png">
        <source media="(prefers-color-scheme: light)" srcset="docs/assets/bento-proofs-light.png">
        <img alt="Lean 4 proof registry showing 1812 proven and 40 conjectural theorems across 255 tracked files" src="docs/assets/bento-proofs-light.png" width="100%">
      </picture>
      <h3>Pure-Kernel Lean 4 Proofs</h3>
      <p>The proof library in <code>ualbf-project/lean4-proofs/</code> tracks 1812 proven theorems and 40 isolated conjectural theorems across 255 Lean files in <code>ualbf-project/proof_manifest.json</code>. Pure-kernel certificate checkers (`checkCert_sound` and `checkShardedCert_sound`) depend only on standard Lean axioms and reject <code>native_decide</code>.</p>
    </td>
    <td width="50%" valign="top">
      <picture>
        <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bento-bounds-dark.png">
        <source media="(prefers-color-scheme: light)" srcset="docs/assets/bento-bounds-light.png">
        <img alt="Verified bounds and sharded certificate status synced from bounds_manifest.json" src="docs/assets/bento-bounds-light.png" width="100%">
      </picture>
      <h3>Sharded Proof-Tree &amp; Omega Certificates</h3>
      <p>The untrusted Rust producer (<code>ualbf_engine</code>) emits SHA-256-indexed proof-tree bundles (<code>--emit-proof-tree-bundle</code>), bounded pure-kernel Lean 4 modules (<code>--emit-lean-cert</code>), and Mathlib-free omega certificates (<code>--emit-omega-cert</code>, including <code>--coprime-3</code>). Resumable parallel verification runs through <code>verify_cert.py</code>.</p>
    </td>
  </tr>
  <tr>
    <td width="50%" valign="top">
      <picture>
        <source media="(prefers-color-scheme: dark)" srcset="docs/assets/terminal-demo.svg">
        <source media="(prefers-color-scheme: light)" srcset="docs/assets/terminal-demo.svg">
        <img alt="Terminal output from reference_search.py checking N below 1000 with zero candidates found" src="docs/assets/terminal-demo.svg" width="100%">
      </picture>
      <h3>Zero-Compilation Reference Search</h3>
      <p><code>ualbf-project/reference_search.py</code> runs exact Python integer and rational arithmetic outside the Trusted Computing Base. Auditors can execute standalone searches or emit Lean-checked proof-tree certificates via <code>make reference-proof-tree</code> without compiling Rust.</p>
    </td>
    <td width="50%" valign="top">
      <picture>
        <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bento-explainer-dark.png">
        <source media="(prefers-color-scheme: light)" srcset="docs/assets/bento-explainer-light.png">
        <img alt="Interactive Astro research site and math explainer synced with project manifests" src="docs/assets/bento-explainer-light.png" width="100%">
      </picture>
      <h3>Astro Research Site &amp; LaTeX Paper</h3>
      <p>GitHub Pages publishes the manifest-synced Astro research site at <a href="https://fderuiter.github.io/quasiperfect/">fderuiter.github.io/quasiperfect</a> alongside the compiled LaTeX paper (<a href="https://fderuiter.github.io/quasiperfect/main.pdf">main.pdf</a>) built from <code>ualbf-project/paper/</code> on every main-branch CI run.</p>
    </td>
  </tr>
</table>

## Quick Start

Run a verified check in under 60 seconds. Use the native toolchains (`elan`, `rustup`, `uv`) or invoke the pure-Python reference search directly with zero compilation.

```bash
# 1. Emit and Lean-verify a proof tree using the pure-Python reference search
cd ualbf-project
make reference-proof-tree

# 2. Build Lean proofs, validator, and Rust engine, then emit and verify a proof tree
make proof-tree
```

To test the exact search immediately without compiling Rust or Lean:

```bash
cd ualbf-project
python3 reference_search.py --bound 1000 --mode search
```

Expected output:

```json
{
  "bound": "1000",
  "candidates_found": [],
  "nodes_visited": 3,
  "pruned_by_rule": {
    "abundancy_deficit_bound": 1,
    "sieve_mod8": 2,
    "target_bound": 2
  }
}
```

<details>
<summary>VS Code Dev Containers, GitHub Codespaces, and Local Toolchain Setup</summary>

Interactive Lean 4 and Rust editing is preconfigured in `ualbf.code-workspace`, `.vscode/extensions.json`, `.vscode/settings.json`, `.vscode/tasks.json`, and `.devcontainer/devcontainer.json`.

### Option A: Dev Containers or GitHub Codespaces

1. Open this repository in VS Code and run **Dev Containers: Reopen in Container** (or open it in GitHub Codespaces).
2. `.devcontainer/post-create.sh` installs the native Ubuntu system libraries, Rust, Lean 4 (`elan`), and Python dependencies, builds **make verification-lib**, and fetches the Mathlib4 cache (**make lean-cache**).
3. Reload the window or open `ualbf.code-workspace`, then open a proof file such as `ualbf-project/lean4-proofs/UALBF/Basic.lean` to inspect live Lean 4 InfoView goals.

### Option B: Local Desktop VS Code

```bash
code ualbf.code-workspace
```

For Astro frontend work only (`site/` and `site-audit/`), Node.js 22 and Biome are sufficient:

```bash
cd ualbf-project
make site-dev
make site-check
```

**Local Prerequisites:** Lean 4 (<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->, see `ualbf-project/lean4-proofs/lean-toolchain`), Rust 1.96.0 (2021 edition), native Z3/GMP/libuv/libclang headers (`libz3-dev`, `libgmp-dev`, `libuv1-dev`, `libclang-dev`), Python 3.11+, Node.js 22 for `site/`, and optional TeX Live for `ualbf-project/paper/`.

</details>

<details>
<summary>Terminal Dashboard (<code>run_gui.py</code>) CLI Flags and Keybindings</summary>

Launch the curses monitoring dashboard from `ualbf-project/rust-engine/`:

```bash
cd ualbf-project/rust-engine
python3 run_gui.py --allow-ephemeral-signing-key
python3 run_gui.py --signing-key-path /path/to/key.hex
python3 run_gui.py --headless --threads 8 --allow-ephemeral-signing-key
```

**Dashboard CLI flags (`run_gui.py` / `ualbf-project/dashboard/cli.py`):**

| Flag | Description |
| --- | --- |
| **--version** | Show dashboard and engine version metadata and exit |
| **--min** | Lower bound exponent (default: 37, corresponding to $10^{37}$) |
| **--max** | Upper bound exponent (default: 46, corresponding to $10^{46}$) |
| **--sieve-limit** | Prime sieve upper limit (0 derives dynamically from manifest bounds) |
| **--max-exponent** | Maximum even exponent for prime powers (0 derives dynamically from target bound) |
| **--prefix-stop** | Prefix stop threshold (default from `ualbf-project/bounds_manifest.json`) |
| **--auto-raise** | Auto-increment bounds and re-run after a successful run |
| **--raise-step** | Exponent increment per auto-raise step (default: 2) |
| **--skip-lean-build** | Skip the Phase 0 Lean 4 `lake build` step |
| **--debug** | Run Rust engine without `--release` |
| **--headless** | Run without the curses GUI, streaming logs directly to stdout |
| **--checkpoint-path** | Path to standalone checkpoint file (default: `checkpoint.json`) |
| **--checkpoint-interval-sec** | Periodic checkpoint flush interval in seconds (default: 30) |
| **--no-resume** | Disable automatic resume from an existing checkpoint and start fresh |
| **--threads** | Maximum number of Rayon worker threads (default: all available cores) |
| **--signing-key-path** | Path to Ed25519 signing key file forwarded to the Rust engine |
| **--allow-ephemeral-signing-key** | Allow generating an ephemeral Ed25519 signing key for local testing |
| **--filter** | Initial case-insensitive pipe-separated live filter for Event Stream logs (short flag: -F) |

**Dashboard keybindings:**

| Key | Action |
| --- | --- |
| 'q' / 'Q' | Quit the dashboard cleanly and terminate active process groups |
| 'p' / 'P' | Pause or resume the active engine subprocess (SIGSTOP / SIGCONT) |
| 'r' / 'R' | Retry same bounds after failure, or raise bounds and re-run after completion |
| 's' / 'S' / 'n' / 'N' | Skip and raise bounds after failure |
| 'e' / 'E' | Export diagnostic snapshot to logs directory |
| 'l' / 'L' | Toggle Lean proof status overlay |
| '/' | Open live Event Stream search prompt |
| 'F3' / 'Shift-F3' | Jump to next or previous Event Stream search match |
| '\' / 'F4' | Open live Event Stream filter prompt (pipe-separated terms) |
| 'v' / 'V' | Cycle Event Stream log severity filter (all / important / error) |
| '↑' / '↓' / 'j' / 'k' / 'PgUp' / 'PgDn' / 'Home' / 'End' | Scroll Event Stream logs or Lean overlay |
| 'Esc' | Close Lean overlay, cancel search prompt, or clear active filter |

</details>

<details>
<summary>Environment Variables (<code>env_manifest.json</code>) and Starter JSON Config</summary>

All runtime environment variables are registered in `env_manifest.json` and documented in the generated table at [ualbf-project/ENV_REFERENCE.md](ualbf-project/ENV_REFERENCE.md). Common variables include:

- `UALBF_CONFIG`: Path to a JSON configuration file supplying engine defaults.
- `UALBF_TARGET_MIN_LOG10` / `UALBF_TARGET_MAX_LOG10`: Search window exponents (defaults: `37` and `46`).
- `UALBF_SIEVE_LIMIT` / `UALBF_MAX_EXPONENT`: Sieve and exponent caps (`0` derives dynamically from `ualbf-project/bounds_manifest.json`).
- `UALBF_CHECKPOINT_PATH` / `UALBF_CHECKPOINT_INTERVAL_SEC`: Crash-safe checkpoint path and flush interval.
- `UALBF_SIGNING_KEY_PATH`: Persistent Ed25519 signing key path.
- `LEAN_SYSROOT`: Path to the Lean toolchain sysroot directory for standard engine builds.

Generate and dry-run a starter JSON configuration offline:

```bash
cd ualbf-project
./target/release/ualbf_engine --init-config ualbf.config.json
./target/release/ualbf_engine --config ualbf.config.json --dry-run
```

</details>

<details>
<summary>Local Building, Certificate Targets, Testing, and macOS Verification</summary>

**Core Makefile targets (run inside `ualbf-project/`):**

```bash
make                    # Build verification-lib, Lean proofs, and Rust engine
make lean               # Fetch Mathlib4 cache and compile Lean 4 library + validator
make rust               # Compile Rust engine (requires prior make lean)
make proof-tree-bundle  # Emit and verify a SHA-256 sharded proof-tree bundle
make lean-cert          # Emit sharded pure-kernel Lean 4 modules for N <= LEAN_CERT_BOUND
make omega-cert         # Emit sharded Mathlib-free omega(N) <= OMEGA_CERT_MAX modules
make check              # Run check-core, check-python, check-paper, and site-check
make verify-sync        # Regenerate specs, run auditor, and confirm clean git status
make help               # List all Makefile targets
```

**Lean 4 pure-kernel verification and paper build (CI parity):**

```bash
(cd ualbf-project/lean4-proofs && lake build -Kwarnings_as_errors UALBF UALBF:static)
(cd ualbf-project/lean4-proofs && lake build UALBF.Certificate.Bound10Cert -K warnings_as_errors=true && python3 ../scripts/check_cert_axioms.py)
(cd ualbf-project/paper && make all)
```

**macOS local testing:** Automated macOS CI runners are retired to conserve runner minutes. On Apple hardware, run `make -C ualbf-project rust`, `cargo test --release` in `ualbf-project/rust-engine/`, and `make -C ualbf-project verify-sync` before opening a pull request.

</details>

## Architecture

UALBF separates untrusted search producers from the Trusted Computing Base (TCB). When verifying proof-tree or pure-kernel certificates, the Rust engine and C-FFI bridge sit outside the TCB: the Lean 4 kernel or compiled Lean checker validates every emitted certificate directly.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/architecture-tcb.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/architecture-tcb.svg">
    <img alt="UALBF architecture and Trusted Computing Base boundary showing untrusted Rust and Python producers feeding SHA-256 certificates into the Lean 4 kernel" src="docs/assets/architecture-tcb.svg" width="100%">
  </picture>
</p>

### Search and Verification Pipeline

```mermaid
%%{init: {'theme': 'neutral'}}%%
flowchart LR
    A["Phase 1: Legendre-Cattaneo Sieve<br/>Filter sigma(p^(2e)) mod 8"] --> B["Phase 2: Prefix DFS<br/>Build coprime prefix N_L"]
    B --> C["Phase 4: Exact Raycast<br/>Tonelli-Shanks, Hensel, CRT"]
    C --> D["Certificate Emitter<br/>Proof-Tree JSON / Lean Shards"]
    D --> E["Lean 4 Kernel Checker<br/>checkCert_sound / checkShardedCert_sound"]
```

> [!IMPORTANT]
> Build Lean 4 before Rust (`make lean` before `make rust`, or run `make` in `ualbf-project/`). The Rust `build.rs` script links against libualbf_UALBF.a produced by `lake build`.

### Deep-Dive Documentation

- [ualbf-project/TCB.md](ualbf-project/TCB.md): Trusted Computing Base inventory, SHA-256 hashes, and verification boundaries.
- [ualbf-project/ENV_REFERENCE.md](ualbf-project/ENV_REFERENCE.md): Generated reference table of active and deprecated `env_manifest.json` variables.
- [ualbf-project/TUNING.md](ualbf-project/TUNING.md): Performance profiling and parameter tuning guide for the Rust engine.
- [AGENTS.md](AGENTS.md): Complete local CI-parity checklist for contributors and coding agents.

> [!NOTE]
> The Rust search engine is an engineering prototype and does not establish a global lower bound on $N$. Several prototype pruning paths rely on unproven assumptions or incomplete enumeration coverage; only Lean-checked theorems and verified proof-tree certificates carry formal guarantees.

## Verified Bounds and Proofs

All numerical bounds below are synchronized with `ualbf-project/bounds_manifest.json` and `ualbf-project/proof_manifest.json`.

| Result | Verified Value / Scope | Source / Status |
| --- | --- | --- |
| Odd perfect square | Every QPN is an odd square ($N = m^2$, $2 \nmid N$) | Proven in Lean 4 (`UALBF/QPN/BasicProperties.lean`) |
| Modulo-8 obstruction | Odd primes $q \mid \sigma(N)$ satisfy $q \equiv 1, 3 \pmod 8$ | Proven in Lean 4 (`UALBF/QPN/Obstruction.lean`) |
| Coprime-3 Euler ceiling | $N / \varphi(N) < 2.0067$ (20067/10000) | Proven in Lean 4, synced in `bounds_manifest.json` |
| 3-divisible Euler ceiling | $N / \varphi(N) < 2.0092$ (20092/10000) | Proven in Lean 4, synced in `bounds_manifest.json` |
| Sub-partition Euler ceilings | $33 \mid N: < 2.00171$; $\gcd(N, 105) = 1: < 2.00074$; $3 \nmid N, 19 \mid N: < 2.00088$ | Proven in Lean 4 (`UALBF/QPN/AbundancyBound.lean`), synced in `bounds_manifest.json` |
| Coprime-15 factor bound | $\omega(N) \ge 16$ when $\gcd(N, 15) = 1$ | Proven in Lean 4 by pure-kernel rfl reduction (`UALBF/QPN/Coprime15Omega16Cert.lean`, `UALBF/QPN/PrasadSunitha.lean`) |
| Coprime-3 factor bound | $\omega(N) \ge 8$ when $\gcd(N, 3) = 1$ | Proven in Lean 4 by pure-kernel rfl reduction |
| Hagis-Cohen factor bound | $\omega(N) \ge 7$ unconditionally for all QPNs | Proven in Lean 4 (`qpn_hagis1982_omega_bound`) |
| Overflow safety threshold | 2000001 / 1000000 | Synced in `bounds_manifest.json` |
| **Search toward 10⁴⁶** | Target window $10^{37} < N < 10^{46}$ (dynamic sieve_limit = 0 and max_exponent = 0) | Prototype target in `bounds_manifest.json`, no lower bound claimed |

### Historical Context and Literature

- P. Cattaneo (1951): Every quasiperfect number is an odd perfect square (*Bollettino dell'Unione Matematica Italiana*).
- P. Hagis Jr. and G. L. Cohen (1982): Every quasiperfect number satisfies $N > 10^{35}$ and $\omega(N) \ge 7$ (*J. Austral. Math. Soc.*).
- V. Siva Rama Prasad and C. Sunitha (2017): Any quasiperfect number with $\gcd(N, 15) = 1$ has $\omega(N) \ge 15$ (*Notes on Number Theory and Discrete Mathematics* 23(3)).
- M. A. Alekseyev (2026): No quasiperfect number exists below $10^{45}$ (arXiv:2601.17832).
- Toyohara, Tao, and Yao (2026): Claim $\omega(N) \ge 8$ for all quasiperfect numbers (arXiv:2608.02066; conditional because enumeration code is not public).
- Full bibliography: `ualbf-project/paper/references.bib`.

## Governance and Contributing

- [CONTRIBUTING.md](CONTRIBUTING.md): Development setup, pre-commit hooks, manifest rules, and pull request checklist.
- [SECURITY.md](SECURITY.md): Private reporting process for soundness bugs, certificate verification flaws, and FFI issues.
- [LICENSE](LICENSE): MIT License terms.

---

SPDX-License-Identifier: MIT
<!-- GENERATED_HASH: 0334b23598b4e121b00bf03c47681c3f2924e045f520752c93f54239c278fc9e -->
