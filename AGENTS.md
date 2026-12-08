# Agent Guidelines

This file provides canonical local development and verification commands to maintain parity with CI (`.github/workflows/ci.yml`).

## Python Quality Checks & Unit Tests

Run the full Python quality gate (matches the `verify-python` CI job):

```bash
cd ualbf-project
make check-python
```

Inside the Nix development shell:

```bash
nix develop --command bash -c "cd ualbf-project && make check-python"
```

`make check-python` automatically builds the native `verification-lib` (`verification_lib.so`) and executes:
- Code literal checks (`scripts/check_literals.py`)
- Metadata verification (`verify_metadata.py`)
- Style & type checks (`black --check .`, `flake8 .`, `mypy .`)
- Documentation & tuning guide validation (`scripts/validate_docs.py --check-specs`, `scripts/validate_tuning_guide.py`)
- Full `pytest` unit test suite (`tests` and `paper`), including all offline certificate verification tests (`tests/test_verify_cert.py`) with 80% coverage gating (`--cov-fail-under=80`) across `verify_cert`, `cert_util`, and all other tracked modules.

## Targeted Certificate Verification Tests

`tests/test_verify_cert.py` runs completely offline using local ephemeral Ed25519 keys, but requires `verification_lib.so` to be built first and `cryptography` to be installed:

```bash
cd ualbf-project
make verification-lib
pytest tests/test_verify_cert.py --no-cov
```

Or with Nix:

```bash
nix develop --command bash -c "cd ualbf-project && make verification-lib && pytest tests/test_verify_cert.py --no-cov"
```

## Documentation Manifest

All Markdown files in the repository must be registered in `docs_manifest.json` so `scripts/validate_docs.py` passes.
