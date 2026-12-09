# Agent & Contributor Verification Guide

This guide defines the local development workflow and CI-parity checks for the UALBF repository. Contributors and coding agents should follow these steps before committing and before opening or updating a pull request.

## 1. Environment Setup

Enter the pinned Nix development shell from the repository root:

```bash
nix develop
```

`nix develop` provides the pinned Rust toolchain, `cargo-llvm-cov`, Lean 4, Z3 (`pkgs.z3` and `pkgs.z3.dev`), `ruff`, `shellcheck`, `actionlint`, `yamllint`, `nodejs`, `biome`, `typescript`, Python 3 with `mypy`, `pytest`, `pytest-cov`, `pytest-mock`, and cryptography, and `pre-commit`. When `.git` is present and the pre-commit/pre-push hooks are not yet installed, the shell hook in `flake.nix` automatically installs them.

For frontend-only work (`site/` and `site-audit/`), enter the lightweight frontend shell instead to avoid realizing Rust, Lean 4, and Z3:

```bash
nix develop .#frontend
```

`nix develop .#frontend` provides only the pinned Node.js, Biome, and TypeScript tooling used by frontend CI.

If running outside Nix, install native Z3 development headers (`libz3-dev` on Debian/Ubuntu or `pkgs.z3.dev` in Nix) because `make check-python` executes unit tests that compile rust-engine/z3-sys as subprocesses (matching `pyproject.toml`).

## 2. Fast Pre-Commit Validation

Local pre-commit hooks are defined in `.pre-commit-config.yaml` using `repo: local` and `language: system` so they use pinned tools from the active environment without remote hook fetches.

Run all configured pre-commit hooks manually across the repository:

```bash
pre-commit run --all-files
```

The commit hooks run fast static checks:

- **Rust formatting** (`rust-fmt`): runs `cargo fmt --check` against `ualbf-project/Cargo.toml` on staged Rust files.
- **Lean formatting** (`lean-fmt`): runs `ualbf-project/scripts/check_lean_fmt.sh` on staged Lean files.
- **Lean code quality** (`lean-quality`): runs `ualbf-project/scripts/check-code-quality.sh` on staged Lean files.
- **Hardcoded literals** (`check-literals`): runs `ualbf-project/scripts/check_literals.py` on staged Rust, Lean, or `bounds_manifest.json` files.
- **Python formatting and linting** (`python-lint`): runs `ruff format --check` and `ruff check` on staged Python files (using the anchored exclusion pattern in `.pre-commit-config.yaml`, which mirrors `pyproject.toml`).
- **Python static type checking** (`python-mypy`): runs `mypy` inside `ualbf-project/` using `pyproject.toml`.
- **Metadata, docs, and tuning guide** (`verify-metadata`, `validate-docs`, `validate-tuning-guide`): run fast manifest, spec, and tuning-guide integrity checks on `pre-commit`.
- **Rust Clippy** (`rust-clippy`, `pre-push` stage): runs the workspace and feature-gated `cargo clippy ... -- -D warnings` checks before pushing.
- **GitHub Actions SHA pins** (`check-action-pins`): runs `ualbf-project/scripts/check_action_pins.py` on staged workflow and composite action YAML files under `.github/`.
- **Shell script linting** (`shellcheck`): runs `shellcheck` on staged shell scripts under `ualbf-project/scripts/`.
- **GitHub Actions workflow linting** (`actionlint`): runs `actionlint` on staged workflow YAML files under `.github/workflows/`.
- **YAML linting** (`yamllint`): runs `yamllint` on staged GitHub workflow, composite action, and Dependabot YAML files, `.pre-commit-config.yaml`, and `.yamllint.yml`.
- **Frontend formatting and linting** (`frontend-biome`): runs `biome check .` inside `site/` and `site-audit/` on staged frontend configuration, script, TypeScript (`.ts`/`.tsx`), CSS, and Astro (`.astro`) files.
- **Frontend TypeScript check** (`frontend-typecheck`): runs `npm run typecheck` (`astro check && tsc --noEmit`) inside `site/` on staged Astro/TypeScript files, `site/astro.config.mjs`, and `site/tsconfig.json`.
- **Frontend reduced-motion CSS check** (`frontend-reduced-motion`): runs `site/scripts/check-frontend-static.mjs` with `--css-only` via Node.js on staged CSS and Astro files under `site/src/`.

Heavier gates (full Lean builds, LaTeX builds, and `cargo llvm-cov`) are intentionally excluded from pre-commit to keep commits fast. Run them before pushing using the commands below.

## 3. Local CI-Parity Verification (Pre-Push)

Every job in the CI workflow (.github/workflows/ci.yml) has a matching local command below.

### Changed-Path Gate Classification (`ci.yml: detect-changes`)

Run from the repository root to preview how `ualbf-project/scripts/classify_ci_paths.py` classifies a newline-delimited list of changed files into the five detect-changes outputs (core, python, paper, frontend, and site_lockfile_without_flake). Unrecognized, empty, or invalid paths fail closed with all four pipeline gates enabled:

```bash
git diff --name-only origin/main...HEAD | python3 ualbf-project/scripts/classify_ci_paths.py
```

### Makefile Quality Targets (`ualbf-project/Makefile`)

Run from the ualbf-project directory:

```bash
cd ualbf-project

# Native Python verification extension (ci.yml: build-verification-lib)
# Builds and stages ualbf-project/verification_lib.so consumed by Stage 2 jobs
# (verify-rust-quality, verify-rust-release-tests, verify-python, verify-paper-sync)
make verification-lib

# Core Rust & Lean quality checks (ci.yml: verify-rust-quality)
# Runs: cargo fmt --check,
#       cargo clippy --workspace --all-targets -- -D warnings,
#       cargo clippy -p verification-lib --features cli,signing --all-targets -- -D warnings,
#       cargo clippy -p verification-lib --features python,signing --all-targets -- -D warnings,
#       cargo clippy -p ualbf_engine --no-default-features --all-targets -- -D warnings,
#       cargo clippy -p ualbf_engine --features lattice --all-targets -- -D warnings,
#       cargo llvm-cov (--workspace and -p verification-lib --features cli,signing),
#       python3 scripts/check_coverage_gates.py --rust-summary target/rust-coverage-summary.json,
#       ./scripts/check_lean_fmt.sh, and ./scripts/check-code-quality.sh
make check-core

# Python style, typing, docs, and unit tests (ci.yml: verify-python)
# Builds verification-lib and runs: check_literals.py, verify_metadata.py,
#       ruff, mypy, validate_docs.py --check-specs,
#       validate_tuning_guide.py, and pytest (including offline certificate
#       verification tests in tests/test_verify_cert_*.py with 80% coverage gating).
# Coverage scope is configured via [tool.coverage.run] in root pyproject.toml;
# when invoking pytest directly from ualbf-project/ with coverage enabled, pass
# `--cov-config=../pyproject.toml`.
make check-python

# Paper unit tests and LaTeX macro synchronization (ci.yml: verify-paper-sync)
make check-paper

# Regenerate specs, run auditor, and verify clean git status (ci.yml: verify-rust-quality)
make verify-sync

# Combined convenience target: runs check-core, check-python, check-paper, and site-check
make check
```

Local invocations should always omit skip flags so every target remains standalone and enforces all guardrails by default. In CI Stage 2 jobs (after Stage 1 `core-gating` or an earlier step in the same job has already passed the corresponding check), `.github/workflows/ci.yml` passes opt-in skip flags to avoid redundant work:

```bash
# CI Stage 2 only (do not use for standalone local verification):
# - SKIP_LEAN_FMT=1 skips ./scripts/check_lean_fmt.sh (already checked by checks.formatting)
# - SKIP_LITERALS_CHECK=1 passes --skip-literals to scripts/check_python_quality.py
#   (already checked by checks.rust-literals)
# - SKIP_STATIC_LINTERS=1 passes --skip-static-linters to scripts/check_python_quality.py
#   (already checked by Stage 1 verify-static-linters)
# - SKIP_VERIFICATION_LIB=1 skips rebuilding verification-lib in check-python,
#   check-paper, and verify-sync when verification_lib.so is already staged
#   (via make verification-lib or a CI artifact)
make check-core SKIP_LEAN_FMT=1
make check-python SKIP_LITERALS_CHECK=1 SKIP_STATIC_LINTERS=1 SKIP_VERIFICATION_LIB=1
make check-paper SKIP_VERIFICATION_LIB=1
make verify-sync SKIP_VERIFICATION_LIB=1
```

### Shell, Action, YAML Linters & Action SHA Pins (`ci.yml: verify-static-linters`)

Run from the repository root to verify GitHub Actions SHA pins (40-character commit SHAs in `.github/workflows/` and `.github/actions/`), shell scripts, workflow syntax, and YAML formatting:

```bash
python3 ualbf-project/scripts/check_action_pins.py
shellcheck ualbf-project/scripts/*.sh
actionlint
yamllint .github/workflows/*.yml .github/actions/*/action.yml .github/dependabot.yml .pre-commit-config.yaml .yamllint.yml
```

### Targeted Certificate Verification Tests

The certificate verification test suite (tests/test_verify_cert_*.py) runs completely offline using local ephemeral Ed25519 keys, but requires the native verification library (`make verification-lib`) to be built first and the Python cryptography package to be installed:

```bash
cd ualbf-project
make verification-lib
pytest tests/test_verify_cert_*.py --no-cov
```

### Rust Workspace Release Tests (`ci.yml: verify-rust-release-tests`)

```bash
cd ualbf-project
cargo test --workspace --release
cargo test -p verification-lib --features cli,signing --release
cargo test -p ualbf_engine --features lattice --release lattice

# Sharded proof-tree bundle smoke test (emit, verify with checkpoint, and resume with --json)
cargo build --release --bin ualbf_engine
TMP_BUNDLE=$(mktemp -d)
./target/release/ualbf_engine --emit-proof-tree-bundle 10000000000 "$TMP_BUNDLE/bundle" --shard-depth 2 --threads 2
python3 verify_cert.py --proof-tree-bundle "$TMP_BUNDLE/bundle" --workers 2 --checkpoint "$TMP_BUNDLE/ckpt.json"
python3 verify_cert.py --proof-tree-bundle "$TMP_BUNDLE/bundle" --workers 2 --checkpoint "$TMP_BUNDLE/ckpt.json" --json
rm -rf "$TMP_BUNDLE"

# Pure-kernel sharded Lean certificate (B = 10) axiom check
cd lean4-proofs
lake build UALBF.Certificate.Bound10Cert -K warnings_as_errors=true
python3 ../scripts/check_cert_axioms.py
```

The pure-kernel axiom check verifies that `UALBF.Certificate.Soundness.checkCert_sound`, `UALBF.Certificate.Soundness.checkShardedCert_sound`, and `UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10` depend only on `[propext, Classical.choice, Quot.sound]` (rejecting `Lean.ofReduceBool`, sorryAx, and `native_decide`).

### Nix Flake Checks (`ci.yml: core-gating`)

Run from the repository root (replace `x86_64-linux` with your system architecture if different):

```bash
NIX_ARCH="${NIX_ARCH:-x86_64-linux}"

nix build .#checks.${NIX_ARCH}.formatting
nix build .#checks.${NIX_ARCH}.warnings
nix build .#checks.${NIX_ARCH}.rust-literals
nix build .#checks.${NIX_ARCH}.latex-paper
```

In `flake.nix`, the Lean flake package builds the Lean 4 proof library with warnings treated as fatal errors (`lakefile.lean` warnings-as-errors mode), and `checks.warnings` directly aliases it so both resolve to the same unified derivation without duplicate compilation. In CI, `core-gating` compiles Lean 4 once via `checks.warnings` and uploads `.lake` as a short-lived artifact consumed by `verify-rust-quality` and `verify-rust-release-tests`.

For local paper build parity with `checks.${NIX_ARCH}.latex-paper` (producing `ualbf-project/paper/main.pdf`):

```bash
cd ualbf-project/paper
make all
```

`make all` runs strict three-pass `pdflatex -shell-escape -interaction=nonstopmode -halt-on-error` and BibTeX without error suppression (`|| true`), followed by `ualbf-project/scripts/parse_latex_log.py` on main.log and the generated BibTeX log (main.blg). Any fatal LaTeX error on any pass, any BibTeX error or warning, any unresolved reference or citation, or a missing BibTeX log fails the build immediately with a non-zero exit code.

The `core-gating` job also dry-run evaluates macOS targets to catch flake evaluation regressions:

```bash
nix eval .#packages.aarch64-darwin --apply "builtins.mapAttrs (n: v: v.drvPath)"
nix eval .#devShells.aarch64-darwin --apply "builtins.mapAttrs (n: v: v.drvPath)"
nix eval .#checks.aarch64-darwin --apply "builtins.mapAttrs (n: v: v.drvPath)"
```

### Frontend Verification (`ci.yml: verify-frontend`)

For fast local static site builds and link/manifest/accessibility checks without Nix, run the Makefile targets from `ualbf-project/`:

```bash
cd ualbf-project
make site-build
make site-check
```

For full CI parity, run the Nix static frontend check and site check build from the repository root, then run the Playwright accessibility and Lighthouse CI audits inside the lightweight frontend shell. Note that `verify-static-linters` also guards against Nix siteNpmDepsHash drift whenever `site/package-lock.json` is modified without updating siteNpmDepsHash in `flake.nix`:

```bash
NIX_ARCH="${NIX_ARCH:-x86_64-linux}"

nix build .#checks.${NIX_ARCH}.frontend-static
SITE_OUT=$(nix build .#checks.${NIX_ARCH}.site --no-link --print-out-paths)
rm -rf site/dist && mkdir -p site/dist && cp -rL "$SITE_OUT"/. site/dist/ && chmod -R u+w site/dist

nix develop .#frontend --command bash -euo pipefail -c '
  cd site-audit
  npm ci
  npx playwright install --with-deps chromium
  npm run test:a11y
  CHROME_BIN="$(node -e "import(\"@playwright/test\").then(m => console.log(m.chromium.executablePath()))")"
  CHROME_PATH="$CHROME_BIN" npm run test:lighthouse
'
```

## 4. Documentation & Specification Governance

- Every Markdown and LaTeX documentation file in the repository must be registered in `docs_manifest.json` with an authority level (authoritative or informal).
- After modifying documentation, manifests (`bounds_manifest.json`, `schema_manifest.json`, `env_manifest.json`, `docs_manifest.json`), or specifications, run:

```bash
cd ualbf-project
make verify-sync
make check-python
```
