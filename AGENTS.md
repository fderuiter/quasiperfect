# Agent & Contributor Verification Guide

This guide defines the local development workflow and CI-parity checks for the UALBF repository. Contributors and coding agents should follow these steps before committing and before opening or updating a pull request.

## 1. Environment Setup

Install the native toolchains matching `.github/actions/`:

- **Lean 4**: install via `elan`; `lean-toolchain` pins the active Lean 4 release (`leanprover/lean4:v4.30.0`).
- **Python (>=3.11) & `uv`**: install project and dev dependencies (`cryptography`, `ruff`, `mypy`, `pytest`, `pytest-cov`, `pytest-mock`, `pygments`, `yamllint`) via `uv pip install`.
- **Frontend (Node.js 22 + Biome)**: install Node.js 22 LTS and `biome` for `site/` and `site-audit/`.
- **Optional linters & LaTeX**: `shellcheck`, `actionlint`, `pre-commit`, and TeX Live (`pdflatex`, `bibtex`, `pygments`) for `ualbf-project/paper/`.

Install local Git hooks once from the repository root:

```bash
pre-commit install --install-hooks
```

## 2. Fast Pre-Commit Validation

Local pre-commit hooks are defined in `.pre-commit-config.yaml` using `repo: local` and `language: system` so they use tools from the active environment without remote hook fetches.

Run all configured pre-commit hooks manually across the repository:

```bash
pre-commit run --all-files
```

The commit hooks run fast static checks:

- **Lean formatting** (`lean-fmt`): runs `ualbf-project/scripts/check_lean_fmt.sh` on staged Lean files.
- **Lean code quality** (`lean-quality`): runs `ualbf-project/scripts/check-code-quality.sh` on staged Lean files.
- **Python formatting and linting** (`python-lint`): runs `ruff format --check` and `ruff check` on staged Python files.
- **Python static type checking** (`python-mypy`): runs `mypy` inside `ualbf-project/` using `pyproject.toml`.
- **Environment reference synchronization** (`sync-env-reference`): runs `ualbf-project/scripts/sync_env_reference.py --check` on staged environment manifest, schema, reference doc, and helper files.
- **Paper reference validation** (`validate-paper`): runs `ualbf-project/scripts/validate_paper.py` on staged LaTeX, BibTeX, and Lean files.
- **README and docs humanization** (`check-readme-humanization`): runs `ualbf-project/scripts/check_readme_humanization.py` on staged root Markdown docs and `docs/assets/*.svg` files.
- **GitHub Actions SHA pins** (`check-action-pins`): runs `ualbf-project/scripts/check_action_pins.py` on staged workflow and composite action YAML files under `.github/`.
- **Shell script linting** (`shellcheck`): runs `shellcheck` on staged shell scripts under `ualbf-project/scripts/`.
- **GitHub Actions workflow linting** (`actionlint`): runs `actionlint` on staged workflow YAML files under `.github/workflows/`.
- **YAML linting** (`yamllint`): runs `yamllint` on staged GitHub workflow, composite action, and Dependabot YAML files, `.pre-commit-config.yaml`, and `.yamllint.yml`.
- **Frontend formatting and linting** (`frontend-biome`): runs `biome check .` inside `site/` and `biome check . ../scripts/capture-readme-assets.ts` inside `site-audit/` on staged frontend and capture-script files.
- **Frontend TypeScript check** (`frontend-typecheck`): runs `npm run typecheck` (`astro check && tsc --noEmit && npm run typecheck:scripts`) inside `site/`, covering both `site/` and `scripts/capture-readme-assets.ts`.
- **Frontend reduced-motion CSS check** (`frontend-reduced-motion`): runs `site/scripts/check-frontend-static.mjs` with `--css-only`.

Heavier gates (full Lean builds and LaTeX builds) are intentionally excluded from pre-commit to keep commits fast. Run them before pushing using the commands below.

## 3. Local CI-Parity Verification (Pre-Push)

Every job in the CI workflow (`.github/workflows/ci.yml`) has a matching local command below.

### Changed-Path Gate Classification (`ci.yml: detect-changes`)

Run from the repository root to preview how `ualbf-project/scripts/classify_ci_paths.py` classifies a newline-delimited list of changed files into the `detect-changes` outputs (`core`, `lean_core`, `lean_certs`, `python`, `paper`, `frontend_lint`, `frontend_static`, `frontend_full`). On `push` events to `main`, `detect-changes` resolves the diff base to the commit SHA of the last successful `push`-on-`main` `ci.yml` run (validated as a local ancestor of both `github.event.before` and `github.sha`), so surviving runs after merge bursts classify all commits across cancelled pending runs. API errors, force pushes, missing or non-ancestor base commits, unrecognized paths, and empty or invalid paths fail closed with all pipeline gates enabled:

```bash
# Preview PR branch changes against origin/main
git diff --name-only origin/main...HEAD | python3 ualbf-project/scripts/classify_ci_paths.py

# Preview cumulative main push range since the last successful main push CI commit
git -c core.quotepath=false diff --no-renames --name-only <last-successful-main-sha> HEAD | python3 ualbf-project/scripts/classify_ci_paths.py
```

### Static Linters, Docs, Formatting & Action SHA Pins (`ci.yml: lint`)

Run from the repository root:

```bash
python3 ualbf-project/scripts/check_action_pins.py
shellcheck ualbf-project/scripts/*.sh
actionlint
yamllint .github/workflows/*.yml .github/actions/*/action.yml .github/dependabot.yml .pre-commit-config.yaml .yamllint.yml
ualbf-project/scripts/check_lean_fmt.sh
ualbf-project/scripts/check-code-quality.sh
npm --prefix .github/tools/markdownlint ci --ignore-scripts
.github/tools/markdownlint/node_modules/.bin/markdownlint-cli2 --config .markdownlint.json README.md CONTRIBUTING.md SECURITY.md AGENTS.md
(cd ualbf-project && python3 scripts/sync_env_reference.py --check && ruff format --check . && ruff check . && mypy . && python3 scripts/validate_paper.py && python3 scripts/check_readme_humanization.py)
```

### Lean 4 Proof Library, Executables & Manifest Export (`ci.yml: lean-core`, `lean-certs`)

```bash
lake exe cache get
lake build NumberTheory Quasiperfect QuasiperfectCerts Search export-manifest zsqrt2-hunter cert-emitter
lake exe zsqrt2-hunter --help
lake exe zsqrt2-hunter --prefix 7 --bound 2 --json
lake exe cert-emitter --help
lake exe cert-emitter
lake exe export-manifest --output manifest.json
```

The compiled `export-manifest` executable inspects the Lean 4 environment directly via `MetaM` and enforces three gates across `NumberTheory`, `Quasiperfect`, `QuasiperfectCerts`, and `Search`: (1) the pure-kernel axiom gate (only standard Lean logical axioms—zero `sorry`, zero `admit`, zero `native_decide`, zero `Lean.ofReduceBool`, and zero custom axioms), (2) the TCB escape gate (no `@[extern]`, `@[implemented_by]`, `@[csimp]`, `unsafe`, or `partial`), and (3) the hardcoded manifest-literal gate (`literal_gate_passed: true` in `manifest.json`) over elaborated expressions. Both `zsqrt2-hunter` and `cert-emitter` are standalone non-TCB executables; verify that invalid flags exit with status `2`.

### Makefile Quality Targets (`ualbf-project/Makefile`)

Run from the `ualbf-project` directory:

```bash
cd ualbf-project

# Lean formatting and code quality checks
make check-core

# Python style, typing, and unit tests (ci.yml: python)
make check-python

# Paper unit tests and LaTeX macro synchronization (ci.yml: paper)
make check-paper

# Combined convenience target: runs check-core, check-python, check-paper, and site-check
make check
```

### LaTeX Paper Compilation (`ci.yml: paper`)

For local paper build parity (producing `ualbf-project/paper/main.pdf`):

```bash
cd ualbf-project/paper
make all
```

`make all` runs strict three-pass `pdflatex -shell-escape -interaction=nonstopmode -halt-on-error` and BibTeX without error suppression (`|| true`), followed by `ualbf-project/scripts/parse_latex_log.py` on `main.log` and `main.blg`.

### Frontend Verification (`ci.yml: frontend-lint`, `frontend-static`, `frontend-full`)

For fast local static site builds, Biome linting, Astro/TypeScript strict typecheck (`npm run typecheck`, including `scripts/capture-readme-assets.ts` via `npm run typecheck:scripts`), and link/manifest/static budget checks (`npm run check` and `npm run check:static`):

```bash
cd ualbf-project
make site-build
make site-check
```

To check `scripts/capture-readme-assets.ts` directly (Biome formatting/linting, strict TypeScript `--noEmit`, and `docs/assets/social-preview.svg` verification against `manifest.json`):

```bash
(cd site-audit && npm run lint)
(cd site && npm run typecheck:scripts)
UALBF_MANIFEST_PATH=manifest.json node scripts/capture-readme-assets.ts --check-svg-only
```

For full CI parity including Playwright WCAG 2.1 AA accessibility and Lighthouse CI audits:

```bash
cd site && npm ci && npm run lint && npm run typecheck && npm run build && npm run check && npm run check:static
cd ../site-audit
npm ci
npm run lint
npx playwright install --with-deps chromium
npm run test:a11y
CHROME_BIN="$(node -e "import('@playwright/test').then(m => console.log(m.chromium.executablePath()))")"
CHROME_PATH="$CHROME_BIN" npm run test:lighthouse
```

## 4. Documentation Governance

- Every Markdown and LaTeX documentation file in the repository is registered in `docs_manifest.json` with an authority level (`authoritative` or `informal`).
- After modifying documentation or paper sources, run `make -C ualbf-project check-python` and `python3 ualbf-project/scripts/check_readme_humanization.py`.
