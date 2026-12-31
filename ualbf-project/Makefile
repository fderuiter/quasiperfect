export PYTHONUNBUFFERED=1

REF_PROOF_TREE_BOUND ?= 1000000
REF_PROOF_TREE_OUT ?= target/ref_proof_tree_$(REF_PROOF_TREE_BOUND).json

# Opt-in skip flags for CI Stage 2 jobs when a check already succeeded
# in an earlier stage or step. Local runs default to 0 (all guardrails enabled).
SKIP_LEAN_FMT ?= 0
SKIP_LEAN_CACHE ?= 0
SKIP_STATIC_LINTERS ?= 0
PYTHON_QUALITY_ARGS := $(strip $(if $(filter 1,$(SKIP_STATIC_LINTERS)),--skip-static-linters,))

# UALBF Project — Monorepo Build Script
#
# Usage:
#   make                      — Build Lean 4 proofs and materialize manifests
#   make lean-cache           — Fetch precompiled Mathlib4 .olean cache (non-fatal if offline)
#   make lean                 — Build Lean 4 proof libraries and executables (export-manifest, zsqrt2-hunter, cert-emitter)
#   make reference-proof-tree — Emit and locally verify a proof-tree certificate via the pure-Python reference search
#   make clean                — Clean Lean build artifacts
#   make check                — Run check-core, check-python, check-paper, and site-check targets
#   make check-core           — Run Lean formatting and code quality checks
#   make check-python         — Run Python style checks, type-checking, and unit tests
#   make sync-env-reference   — Regenerate ENV_REFERENCE.md from env_manifest.json
#   make check-env-reference  — Verify env_manifest.json schema and ENV_REFERENCE.md sync
#   make sync-readme-bounds   — Regenerate README.md Verified Bounds table from manifest.json
#   make check-readme-bounds  — Verify README.md Verified Bounds table and Lean file citations against manifest.json
#   make check-paper          — Verify paper unit tests and LaTeX macro synchronization
#   make site-build           — Build the Astro Islands static research site in ../site
#   make site-dev             — Run the Astro local development server for ../site
#   make site-check           — Build and validate the static site (Biome, Astro/TS typecheck, links, manifests, static budgets)

.PHONY: all
all: lean ## Build Lean 4 proofs and materialize build-time manifests

.PHONY: help
help: ## Display available targets and descriptions
	@grep -E '^[a-zA-Z0-9_-]+:.*##' $(MAKEFILE_LIST) | awk 'BEGIN {FS = ":.*##[ ]*"}; {printf "%-22s %s\n", $$1, $$2}'

.PHONY: lean-cache
lean-cache: ## Fetch precompiled Mathlib4 .olean cache (non-fatal if offline)
	-cd .. && lake exe cache get

.PHONY: lean
lean: ## Build Lean 4 proof libraries and executables and export manifest.json
ifneq ($(SKIP_LEAN_CACHE),1)
	@if [ ! -d ../.lake/build ]; then \
		echo "Fetching precompiled Mathlib cache (set SKIP_LEAN_CACHE=1 to skip)..."; \
		(cd .. && lake exe cache get) || echo "Warning: lake exe cache get failed; falling back to building Mathlib from source."; \
	fi
endif
	cd .. && lake build NumberTheory Quasiperfect QuasiperfectCerts Search export-manifest zsqrt2-hunter cert-emitter
	cd .. && lake env lean -DwarningAsError=true Search/ExportManifest/Tests.lean
	cd .. && lake exe export-manifest --output manifest.json

.PHONY: reference-proof-tree
reference-proof-tree: ## Emit and locally verify a proof-tree certificate via the pure-Python reference search
	@set -eu; \
	mkdir -p "$$(dirname "$(REF_PROOF_TREE_OUT)")"; \
	python3 reference_search.py --bound "$(REF_PROOF_TREE_BOUND)" --output "$(REF_PROOF_TREE_OUT)" --verify

.PHONY: check
check: check-core check-python check-paper site-check ## Run check-core, check-python, check-paper, and site-check targets

.PHONY: check-core
check-core: ## Run Lean formatting and code quality checks
ifeq ($(SKIP_LEAN_FMT),1)
	@echo "Skipping ./scripts/check_lean_fmt.sh (SKIP_LEAN_FMT=1)"
else
	./scripts/check_lean_fmt.sh
endif
	./scripts/check-code-quality.sh
	cd .. && lake env lean -DwarningAsError=true Search/ExportManifest/Tests.lean

.PHONY: check-python
check-python: ## Run Python style checks, type-checking, and unit tests
	python3 scripts/check_python_quality.py$(if $(PYTHON_QUALITY_ARGS), $(PYTHON_QUALITY_ARGS),)

.PHONY: sync-env-reference
sync-env-reference: ## Regenerate ENV_REFERENCE.md from env_manifest.json
	python3 scripts/sync_env_reference.py

.PHONY: check-env-reference
check-env-reference: ## Verify env_manifest.json schema and ENV_REFERENCE.md sync
	python3 scripts/sync_env_reference.py --check

.PHONY: sync-readme-bounds
sync-readme-bounds: ## Regenerate README.md Verified Bounds table from manifest.json
	python3 scripts/sync_readme_bounds.py

.PHONY: check-readme-bounds
check-readme-bounds: ## Verify README.md Verified Bounds table and Lean file citations against manifest.json
	python3 scripts/sync_readme_bounds.py --check

.PHONY: check-paper
check-paper: ## Verify paper unit tests and LaTeX macro synchronization
	python3 scripts/verify_paper_sync.py

.PHONY: site-build
site-build: ## Build the Astro Islands static research site in ../site
	@set -eu; \
	manifest_path="$(abspath $(CURDIR)/../manifest.json)"; \
	lean_proofs_dir="$(abspath $(CURDIR)/..)"; \
	if [ ! -f "$$manifest_path" ]; then \
		(cd .. && lake exe export-manifest --output manifest.json); \
	fi; \
	cd ../site; \
	if [ ! -d node_modules ]; then npm ci; fi; \
	UALBF_MANIFEST_PATH="$$manifest_path" UALBF_LEAN_PROOFS_DIR="$$lean_proofs_dir" npm run build

.PHONY: site-dev
site-dev: ## Run the Astro local development server for ../site
	@set -eu; \
	manifest_path="$(abspath $(CURDIR)/../manifest.json)"; \
	lean_proofs_dir="$(abspath $(CURDIR)/..)"; \
	if [ ! -f "$$manifest_path" ]; then \
		(cd .. && lake exe export-manifest --output manifest.json); \
	fi; \
	cd ../site; \
	if [ ! -d node_modules ]; then npm ci; fi; \
	UALBF_MANIFEST_PATH="$$manifest_path" UALBF_LEAN_PROOFS_DIR="$$lean_proofs_dir" npm run dev

.PHONY: site-check
site-check: site-build ## Validate static site (Biome, Astro/TS typecheck, links, manifests, static budgets)
	@set -eu; \
	manifest_path="$(abspath $(CURDIR)/../manifest.json)"; \
	lean_proofs_dir="$(abspath $(CURDIR)/..)"; \
	(cd ../site && npm run lint); \
	(cd ../site-audit && npm run lint); \
	(cd ../site && npm run typecheck); \
	(cd ../site && UALBF_MANIFEST_PATH="$$manifest_path" UALBF_LEAN_PROOFS_DIR="$$lean_proofs_dir" npm run check); \
	(cd ../site && npm run check:static)

.PHONY: clean
clean: ## Clean Lean build artifacts
	@if command -v lake >/dev/null 2>&1; then (cd .. && lake clean); fi
