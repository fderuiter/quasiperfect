# Contributing to UALBF

Contributions are welcome across the Lean 4 proof library, Python reference and build tooling, LaTeX paper, and Astro research site.

## Development Environment

Install the native toolchains matching `.github/actions/`:

- **Lean 4**: install via `elan` (version pinned in `lean-toolchain`).
- **Python (>=3.11) and `uv`**: install project and dev dependencies (`cryptography`, `ruff`, `mypy`, `pytest`, `pytest-cov`, `pytest-mock`, `pygments`, `yamllint`).
- **Node.js 22 and Biome**: for Astro site changes in `site/` and `site-audit/`.

See [AGENTS.md](AGENTS.md) for the complete local CI-parity guide and per-pipeline commands.

## Pre-Commit and Quality Checks

Local pre-commit hooks in `.pre-commit-config.yaml` run fast formatting, linting, and manifest checks on staged files. Run them manually across the repository with:

```bash
pre-commit run --all-files
```

Before opening a pull request, run the checks that match the area you modified:

- Lean 4 proofs and `Search/` executables (from the repository root): `lake build NumberTheory Quasiperfect Search QuasiperfectCerts.Bound10Cert export-manifest zsqrt2-hunter cert-emitter`, `lake exe export-manifest --output manifest.json`, `lake exe zsqrt2-hunter --help`, `lake exe cert-emitter --help`, and `make -C ualbf-project check-core`
- Python scripts and tests (from `ualbf-project/`): `make check-python`
- LaTeX paper (from `ualbf-project/`): `make check-paper`
- Astro research site (from `ualbf-project/`): `make site-check`
- Root documentation and SVG prose guardrails (from `ualbf-project/`): `python3 scripts/check_readme_humanization.py`

## Documentation and Manifest Rules

Every Markdown, LaTeX, and authored site content file must be registered in `docs_manifest.json` with an authority level (authoritative or informal). Keep these constraints in mind when editing documentation:

1. Sync numerical bounds with `ualbf-project/bounds_manifest.json` and theorem counts with `ualbf-project/proof_manifest.json`.
2. Preserve TOOLCHAIN_VERSION and GENERATED_HASH comment markers in `README.md`.
3. Pin every external GitHub Actions reference in `.github/workflows/` and `.github/actions/` to a full 40-character commit SHA and verify with `python3 ualbf-project/scripts/check_action_pins.py`.

## Pull Request Guidelines

- Keep pull requests focused on a single logical change.
- Describe the motivation, verification commands executed, and any manifest or TCB impact in the pull request description.
- Do not bypass or weaken existing CI checks, Lean proof checks, or coverage gates.
