# UALBF Project Status and Open Work

Open work is tracked in [GitHub issues](https://github.com/fderuiter/quasiperfect/issues). This file only summarizes where the project stands.

**Toolchain:** <!-- TOOLCHAIN_ENV_START -->leanprover/lean4:v4.30.0<!-- TOOLCHAIN_ENV_END --> (`lean-toolchain` pins <!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->), with Mathlib pinned in `lake-manifest.json`.

## What is established

- The root Pure Lean 4 library (`NumberTheory/`, `Quasiperfect/`, `QuasiperfectCerts/`, and `Search/`, configured in `lakefile.toml`) builds with warnings as errors. Live theorem counts, proof-file checksums, and axiom audits are exported directly from the compiled Lean environment into `manifest.json` by `lake exe export-manifest`, with zero whitelisted axioms, zero `sorry`, zero `admit`, and zero `native_decide` (see `TCB.md`).
- Proven results about a quasiperfect number $N$ include:
  - $N$ is an odd perfect square (`Quasiperfect/BasicProperties.lean`).
  - $N$ satisfies the mod-8 and mod-24 (Touchard) residue constraints on $\sigma(N)$ (`Quasiperfect/Obstruction.lean`).
  - If $\gcd(N, 15) = 1$, then $\omega(N) \ge 16$ (pure-kernel `rfl` certificate in `Quasiperfect/Coprime15Omega16Cert.lean` and `Quasiperfect/PrasadSunitha.lean`).
  - If $\gcd(N, 3) = 1$, then $\omega(N) \ge 8$ (via `Quasiperfect/HagisCohen.lean` and `Quasiperfect/PrasadSunitha.lean`).
  - Unconditionally (including $3 \mid N$), $\omega(N) \ge 7$ (pure-kernel Hagis & Cohen certificate in `Quasiperfect/HagisCohen.lean`).
  - Every positive integer $N < 10^{10}$ is not quasiperfect, proved via pure-kernel sharded certificates in `QuasiperfectCerts/Bound10Cert.lean` (`UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10`).
  - The cyclotomic and Zsigmondy forcing lemmas about primes dividing $\sigma(N)$.

## What is not established

- **No machine-checked lower bound on $N$ beyond $10^{10}$.** Larger search ranges remain open for pure-kernel certification. The pure-Python reference implementation (`ualbf-project/reference_search.py`) and standalone `Search` CLI executables (`lake exe zsqrt2-hunter`, `lake exe cert-emitter`) are outside the Trusted Computing Base.
- The current literature bounds are $N > 10^{45}$ (Alekseyev 2026) and $\omega(N) \ge 7$ (Hagis & Cohen 1982). An $\omega(N) \ge 8$ claim (Toyohara–Tao–Yao 2026) is still conditional.

## Direction

All legacy Rust search engine, C-FFI bridge, and standalone external validator components have been retired so that Lean 4 and Mathlib4 form the sole mathematical Trusted Computing Base. Proof-tree certificates are verified directly inside the Lean 4 kernel (`Quasiperfect/Kernel/` and `QuasiperfectCerts/`), while `make reference-proof-tree` runs the non-TCB pure-Python reference search for small bounds and `lake exe export-manifest --output manifest.json` exports build-time theorem metadata for the LaTeX paper and Astro research site. Scaling pure-kernel sharded certificates to larger bounds continues to be tracked in GitHub issues.

The April 2026 remediation checklist that used to live in this file is complete. It remains in the git history.
