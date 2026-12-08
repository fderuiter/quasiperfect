# UALBF Project Status and Open Work

Open work is tracked in [GitHub issues](https://github.com/fderuiter/quasiperfect/issues). This file only summarizes where the project stands.

**Toolchain:** <!-- TOOLCHAIN_ENV_START -->leanprover/lean4:v4.30.0<!-- TOOLCHAIN_ENV_END --> (`lean-toolchain` pins <!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->), with Mathlib pinned in `lake-manifest.json`.

## What is established

- The Lean library builds with warnings as errors. Of the 93 theorems registered in `proof_manifest.json`, 91 are `proven` and 2 are `conjectural` (conditional on `ABCConjectureStatement` in `UALBF/Pure/ABCConjecture.lean`), and no axioms are whitelisted (see `TCB.md` §4a).
- Proven results about a quasiperfect number N include:
  - N is an odd perfect square.
  - N satisfies the mod-8 and mod-24 (Touchard) residue constraints on σ(N).
  - If gcd(N, 15) = 1, then ω(N) ≥ 15.
  - If gcd(N, 3) = 1, then ω(N) ≥ 8 (pure-kernel `rfl` certificate in `UALBF/QPN/Coprime3Omega8Cert.lean`).
  - Unconditionally (including 3 ∣ N), ω(N) ≥ 7 (pure-kernel Hagis & Cohen certificate in `UALBF/QPN/HagisCohenCert.lean`).
  - The cyclotomic and Zsigmondy forcing lemmas about primes dividing σ(N).

## What is not established

- **No lower bound on N.** The search engine is a prototype. Although `bounds_manifest.json` configures dynamic defaults (`sieve_limit: 0` and `max_exponent: 0`), several pruning rules rest on assumptions that are not proven, and trace events label each prune with the theorem behind it or the assumption it makes.
- The current literature bounds are N > 10⁴⁵ (Alekseyev 2026) and ω(N) ≥ 7 (Hagis & Cohen 1982). An ω(N) ≥ 8 claim (Toyohara–Tao–Yao 2026) is still conditional.

## Direction

The Lean-checked proof-tree certificate workflow is live: `make proof-tree` builds the Rust engine and the standalone Lean 4 validator (`Validator.lean` backed by `UALBF/Certificate/`), emits a bounded proof-tree certificate via `--emit-proof-tree`, and verifies it via `verify_cert.py --proof-tree`—removing the Rust engine and C-FFI bridge from the Trusted Computing Base. Scaling proof-tree certificate generation to larger bounds continues to be tracked in epic #569.

The April 2026 remediation checklist that used to live in this file is complete. It remains in the git history.
