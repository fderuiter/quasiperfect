<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/hero-mark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/hero-mark.svg">
    <img alt="UALBF Unified Algebraic-Lattice Bipartition Framework mark" src="docs/assets/hero-mark.svg" width="540">
  </picture>

  <h1>Unified Algebraic-Lattice Bipartition Framework (UALBF)</h1>

  <p>Machine-checked Lean 4 proofs and pure-kernel sharded certificates for quasiperfect numbers.</p>

  <p>
    <a href="https://github.com/fderuiter/quasiperfect/actions/workflows/ci.yml">
      <img alt="CI status" src="https://github.com/fderuiter/quasiperfect/actions/workflows/ci.yml/badge.svg">
    </a>
    <a href="https://fderuiter.github.io/quasiperfect/">
      <img alt="GitHub Pages status" src="https://github.com/fderuiter/quasiperfect/actions/workflows/pages.yml/badge.svg">
    </a>
    <a href="lean-toolchain">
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
      <img alt="UALBF interactive research site overview showing proven Lean 4 theorems, proof files, and omega(N) >= 16" src="docs/assets/site-overview-light.png" width="100%">
    </picture>
  </a>
</p>

## Features

A **quasiperfect number** (QPN) is a positive integer $N$ satisfying $\sigma(N) = 2N + 1$, where $\sigma$ is the sum-of-divisors function. No quasiperfect number is known, and no proof rules out all $N$. UALBF combines a Lean 4 + Mathlib4 proof library (<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->), pure-kernel proof-tree certificate checkers, a pure-Python reference search, a LaTeX paper, and a static Astro research site.

<table>
  <tr>
    <td width="50%" valign="top">
      <picture>
        <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bento-proofs-dark.png">
        <source media="(prefers-color-scheme: light)" srcset="docs/assets/bento-proofs-light.png">
        <img alt="Lean 4 proof registry showing proven theorems across tracked files" src="docs/assets/bento-proofs-light.png" width="100%">
      </picture>
      <h3>Pure-Kernel Lean 4 Proofs</h3>
      <p>The Lean 4 library (<code>NumberTheory/</code>, <code>Quasiperfect/</code>, <code>QuasiperfectCerts/</code>, and <code>Search/</code>) is built at the repository root via <code>lakefile.toml</code> and exported directly from the Lean environment via <code>lake exe export-manifest</code>. Pure-kernel certificate checkers (<code>checkCert_sound</code> and <code>checkShardedCert_sound</code>) depend only on standard Lean axioms and reject <code>native_decide</code>.</p>
    </td>
    <td width="50%" valign="top">
      <picture>
        <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bento-bounds-dark.png">
        <source media="(prefers-color-scheme: light)" srcset="docs/assets/bento-bounds-light.png">
        <img alt="Verified bounds and sharded certificate status synced from manifest.json" src="docs/assets/bento-bounds-light.png" width="100%">
      </picture>
      <h3>Sharded Proof-Tree &amp; Omega Certificates</h3>
      <p>Pure-kernel sharded Lean 4 certificate modules in <code>QuasiperfectCerts/</code> (such as <code>QuasiperfectCerts/Bound10Cert.lean</code>) and omega-bound verifiers in <code>Quasiperfect/Kernel/</code> are checked directly by the Lean 4 kernel with zero Mathlib overhead in shard leaves.</p>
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
      <p><code>ualbf-project/reference_search.py</code> runs exact Python integer and rational arithmetic outside the Trusted Computing Base. Auditors can execute standalone searches or emit locally verified proof-tree JSON certificates via <code>make reference-proof-tree</code>.</p>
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

Build the Lean 4 proof library and export the theorem manifest from the repository root, or run the zero-compilation Python reference search immediately:

```bash
# 1. Fetch Mathlib4 cache, build all Lean 4 libraries and executables, and export the manifest
lake exe cache get
lake build NumberTheory Quasiperfect Search QuasiperfectCerts.Bound10Cert export-manifest zsqrt2-hunter cert-emitter
lake exe export-manifest --output manifest.json

# 2. Run the standalone Search CLI executables (outside the TCB)
lake exe zsqrt2-hunter --prefix 7 --json
lake exe cert-emitter

# 3. Emit and locally verify a proof tree using the pure-Python reference search
cd ualbf-project
make reference-proof-tree
```

To test the exact search immediately without compiling Lean:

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

Interactive Lean 4 editing is preconfigured in `ualbf.code-workspace`, `.vscode/extensions.json`, `.vscode/settings.json`, `.vscode/tasks.json`, and `.devcontainer/devcontainer.json`.

### Option A: Dev Containers or GitHub Codespaces

1. Open this repository in VS Code and run **Dev Containers: Reopen in Container** (or open it in GitHub Codespaces).
2. `.devcontainer/post-create.sh` installs Lean 4 (`elan`), Python dependencies, and fetches the Mathlib4 cache (`lake exe cache get`).
3. Reload the window or open `ualbf.code-workspace`, then open a proof file such as `Quasiperfect/Basic.lean` to inspect live Lean 4 InfoView goals.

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

**Local Prerequisites:** Lean 4 (<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->, see `lean-toolchain`), Python 3.11+, Node.js 22 for `site/`, and optional TeX Live for `ualbf-project/paper/`.

</details>

<details>
<summary>Local Building, Manifest Export, and Testing</summary>

**Core Makefile targets (run inside `ualbf-project/`):**

```bash
make                      # Fetch Mathlib4 cache and build all Lean 4 proof targets
make lean                 # Build Lean 4 libraries and executables (export-manifest, zsqrt2-hunter, cert-emitter)
make export-manifest      # Run lake exe export-manifest to emit manifest.json
make reference-proof-tree # Run pure-Python reference search proof-tree check
make check                # Run check-core, check-python, check-paper, and site-check
make help                 # List all Makefile targets
```

**Lean 4 pure-kernel verification and paper build (CI parity):**

```bash
lake build NumberTheory Quasiperfect Search QuasiperfectCerts.Bound10Cert export-manifest zsqrt2-hunter cert-emitter
lake exe export-manifest --output manifest.json
lake exe zsqrt2-hunter --help
lake exe zsqrt2-hunter --prefix 7 --json
lake exe cert-emitter --help
lake exe cert-emitter
(cd ualbf-project/paper && make all)
```

</details>

## Architecture

UALBF keeps the mathematical Trusted Computing Base (TCB) strictly inside **Lean 4** and **Mathlib4**. Pure-kernel certificate checkers (`checkCert_sound` and `checkShardedCert_sound`) verify proof-tree modules directly inside the Lean 4 kernel, while `lake exe export-manifest` exports verified theorem metadata directly from the compiled Lean environment. *(Historical note: an early prototype explored an external Rust search engine, which we retired in favor of the pure-Lean kernel verification architecture used today.)*

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/architecture-tcb.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/architecture-tcb.svg">
    <img alt="UALBF architecture and Trusted Computing Base boundary showing Lean 4 and Mathlib4 as the sole TCB with non-TCB Python, paper, and site tooling" src="docs/assets/architecture-tcb.svg" width="100%">
  </picture>
</p>

### Deep-Dive Documentation

- [ualbf-project/TCB.md](ualbf-project/TCB.md): Trusted Computing Base specification and verification boundaries.
- [ualbf-project/ENV_REFERENCE.md](ualbf-project/ENV_REFERENCE.md): Generated reference table of `env_manifest.json` variables.
- [AGENTS.md](AGENTS.md): Complete local CI-parity checklist for contributors and coding agents.

## Verified Bounds and Proofs

<!-- VERIFIED_BOUNDS_START -->
All numerical bounds below are synchronized with `manifest.json` (`lake exe export-manifest`).

| Result | Verified Value / Scope | Source / Status |
| --- | --- | --- |
| Odd perfect square | Every QPN is an odd square ($N = m^2$, $2 \nmid N$) | Proven in Lean 4 (`Quasiperfect/BasicProperties.lean`) |
| Modulo-8 obstruction | Odd primes $q \mid \sigma(N)$ satisfy $q \equiv 1, 3 \pmod 8$ | Proven in Lean 4 (`Quasiperfect/Obstruction.lean`) |
| Unconditional analytical lower bound | $N \ge 1.19714e32$ ($N \ge 10^{32}$) | Proven in Lean 4 (`QuasiperfectCerts/AnalyticalLowerBoundCert.lean`, `qpn_lower_bound_unconditional`) |
| Largest prime factors of $N$ | $P^+(N) \ge 103$, $P_2^+(N) \ge 71$, $P_3^+(N) \ge 41$, $P_4^+(N) \ge 29$ | Proven in Lean 4 (`QuasiperfectCerts/LargestPrimeFactorCert.lean`) |
| Smoothness lower bound | $P^+(\sigma(N)) = P^+(2N+1) \ge 331$ | Proven in Lean 4 (`QuasiperfectCerts/SigmaSmoothness331Cert.lean`) |
| Total prime multiplicity | $\Omega(N) \ge 24$ unconditionally | Proven in Lean 4 (`QuasiperfectCerts/MultiplicityBoundsCert.lean`) |
| Divisor count lower bound | $\tau(N) \ge 25,515$ unconditionally | Proven in Lean 4 (`QuasiperfectCerts/MultiplicityBoundsCert.lean`) |
| Hagis-Cohen factor bound | $\omega(N) \ge 7$ unconditionally for all QPNs | Proven in Lean 4 (`qpn_hagis1982_omega_bound`) |
| Coprime-3 factor bound | $\omega(N) \ge 10$ when $\gcd(N, 3) = 1$ | Proven in Lean 4 by pure-kernel reduction (`QuasiperfectCerts/Coprime3Omega10Cert.lean`) |
| Coprime-15 factor bound | $\omega(N) \ge 16$ when $\gcd(N, 15) = 1$ | Proven in Lean 4 by pure-kernel rfl reduction (`QuasiperfectCerts/Coprime15Omega16Cert.lean`, `Quasiperfect/PrasadSunitha.lean`) |
| Coprime-partition factor bounds | $\gcd(N,21)=1: \ge 12$; $\gcd(N,105)=1: \ge 28$; $\gcd(N,1155)=1: \ge 42$; $\gcd(N,15015)=1: \ge 62$ | Proven in Lean 4 (`QuasiperfectCerts/Coprime105Omega28Cert.lean`) |
| Coprime-3 Euler ceiling | $N / \varphi(N) < 2.0067$ (20067/10000) | Proven in Lean 4, synced in `manifest.json` |
| 3-divisible Euler ceiling | $N / \varphi(N) < 2.0092$ (20092/10000) | Proven in Lean 4, synced in `manifest.json` |
| Sub-partition Euler ceilings | $33 \mid N: < 2.00171$ (200171/100000); $\gcd(N, 105) = 1: < 2.00074$ (200074/100000); $3 \nmid N, 19 \mid N: < 2.00088$ (200088/100000) | Proven in Lean 4 (`Quasiperfect/AbundancyBound.lean`), synced in `manifest.json` |
| Overflow safety threshold | 2000001 / 1000000 | Synced in `manifest.json` |

**Search Target (Non-Proof):** Target window $10^{37} < N < 10^{46}$ (dynamic `sieve_limit = 0` and `max_exponent = 0` in `manifest.json`; this is a search target only and establishes no lower bound on $N$).
<!-- VERIFIED_BOUNDS_END -->

### Historical Context and Literature

- P. Cattaneo (1951): Every quasiperfect number is an odd perfect square (*Bollettino dell'Unione Matematica Italiana*).
- P. Hagis Jr. and G. L. Cohen (1982): Every quasiperfect number satisfies $N > 10^{35}$ and $\omega(N) \ge 7$ (*J. Austral. Math. Soc.*).
- V. Siva Rama Prasad and C. Sunitha (2017): Any quasiperfect number with $\gcd(N, 15) = 1$ has $\omega(N) \ge 15$ (*Notes on Number Theory and Discrete Mathematics* 23(3)).
- M. A. Alekseyev (2026): No quasiperfect number exists below $10^{45}$ (arXiv:2601.17832).
- Toyohara, Tao, and Yao (2026): Claim $\omega(N) \ge 8$ for all quasiperfect numbers (arXiv:2608.02066; conditional because enumeration code is not public).
- Full bibliography: `ualbf-project/paper/references.bib`.

## Governance and Contributing

- [CONTRIBUTING.md](CONTRIBUTING.md): Development setup, pre-commit hooks, manifest rules, and pull request checklist.
- [SECURITY.md](SECURITY.md): Private reporting process for soundness bugs and certificate verification flaws.
- [LICENSE](LICENSE): MIT License terms.

---

SPDX-License-Identifier: MIT
<!-- GENERATED_HASH: 0334b23598b4e121b00bf03c47681c3f2924e045f520752c93f54239c278fc9e -->
