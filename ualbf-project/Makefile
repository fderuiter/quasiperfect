export PYTHONUNBUFFERED=1

PROOF_TREE_BOUND ?= 1000
PROOF_TREE_OUT ?= target/proof_tree_$(PROOF_TREE_BOUND).json
PROOF_TREE_BUNDLE_BOUND ?= 10000000000
PROOF_TREE_BUNDLE_DIR ?= target/proof_tree_bundle_$(PROOF_TREE_BUNDLE_BOUND)
PROOF_TREE_SHARD_DEPTH ?= 2
PROOF_TREE_WORKERS ?= 2
REF_PROOF_TREE_BOUND ?= 1000000
REF_PROOF_TREE_OUT ?= target/ref_proof_tree_$(REF_PROOF_TREE_BOUND).json

# Opt-in skip flags for CI Stage 2 jobs when a check or build already succeeded
# in an earlier stage or step. Local runs default to 0 (all guardrails enabled).
SKIP_LEAN_FMT ?= 0
SKIP_LEAN_CACHE ?= 0
SKIP_LITERALS_CHECK ?= 0
SKIP_VERIFICATION_LIB ?= 0
VERIFICATION_LIB_DEPS := $(if $(filter 1,$(SKIP_VERIFICATION_LIB)),verify-prebuilt-verification-lib,verification-lib)

# UALBF Project — Monorepo Build Script
#
# Usage:
#   make          — Build Lean proofs, then Rust engine
#   make lean-cache — Fetch precompiled Mathlib4 .olean cache (non-fatal if offline)
#   make lean     — Build only Lean (fetches Mathlib cache on first build; set SKIP_LEAN_CACHE=1 to skip)
#   make rust     — Build only Rust (requires prior `make lean`)
#   make proof-tree — Build engine & validator, emit a proof-tree certificate, and verify it with Lean
#   make proof-tree-bundle — Emit a sharded proof-tree bundle and verify it in parallel with Lean
#   make reference-proof-tree — Emit a proof-tree certificate via the pure-Python reference search and verify it with Lean
#   make verification-lib — Build and stage the native verification_lib Python extension
#   make clean    — Clean Lean, Rust, and verification_lib build artifacts
#   make check    — Runs check-core, check-python, check-paper, and site-check targets
#   make check-core — Runs Rust formatting and Clippy, and Lean formatting
#   make check-python — Runs Python style checks, type-checking, doc validation, and unit tests
#   make check-paper — Verifies paper unit tests and LaTeX macro synchronization
#   make export-site-data — Export deterministic site-data/verified_claims.json bundle
#   make verify-site-data — Verify site-data/verified_claims.json matches authoritative manifests
#   make verify-sync — Verify generated specifications alignment and workspace cleanliness
#   make site-build — Build the Astro Islands static research site in ../site
#   make site-dev   — Run the Astro local development server for ../site
#   make site-check — Build and validate the static site (Biome, Astro/TS typecheck, links, manifests, static budgets)
#
# IMPORTANT: Lean must be built BEFORE Rust, as the Rust engine
# links against the Lean C-IR static library produced by `lake build`.

.PHONY: all
all: verification-lib lean rust ## Build Lean proofs, then Rust engine

.PHONY: proof-tree
proof-tree: all ## Emit a bounded proof-tree certificate and verify it with the Lean 4 validator
	@set -eu; \
	engine=""; \
	for candidate in \
		"$${CARGO_TARGET_DIR:+$${CARGO_TARGET_DIR}/release/ualbf_engine}" \
		"target/release/ualbf_engine" \
		"rust-engine/target/release/ualbf_engine" \
		"../target/release/ualbf_engine"; do \
		if [ -n "$$candidate" ] && [ -x "$$candidate" ]; then \
			engine="$$candidate"; \
			break; \
		fi; \
	done; \
	if [ -z "$$engine" ]; then \
		echo "Error: compiled ualbf_engine binary not found after build (checked CARGO_TARGET_DIR and target/release/ualbf_engine)." >&2; \
		exit 1; \
	fi; \
	mkdir -p "$$(dirname "$(PROOF_TREE_OUT)")"; \
	"$$engine" --emit-proof-tree "$(PROOF_TREE_BOUND)" "$(PROOF_TREE_OUT)"; \
	python3 verify_cert.py --proof-tree "$(PROOF_TREE_OUT)"

.PHONY: proof-tree-bundle
proof-tree-bundle: all ## Emit a sharded proof-tree bundle and verify it in parallel with the Lean 4 validator
	@set -eu; \
	engine=""; \
	for candidate in \
		"$${CARGO_TARGET_DIR:+$${CARGO_TARGET_DIR}/release/ualbf_engine}" \
		"target/release/ualbf_engine" \
		"rust-engine/target/release/ualbf_engine" \
		"../target/release/ualbf_engine"; do \
		if [ -n "$$candidate" ] && [ -x "$$candidate" ]; then \
			engine="$$candidate"; \
			break; \
		fi; \
	done; \
	if [ -z "$$engine" ]; then \
		echo "Error: compiled ualbf_engine binary not found after build (checked CARGO_TARGET_DIR and target/release/ualbf_engine)." >&2; \
		exit 1; \
	fi; \
	"$$engine" --emit-proof-tree-bundle "$(PROOF_TREE_BUNDLE_BOUND)" "$(PROOF_TREE_BUNDLE_DIR)" --shard-depth "$(PROOF_TREE_SHARD_DEPTH)"; \
	python3 verify_cert.py --proof-tree-bundle "$(PROOF_TREE_BUNDLE_DIR)" --workers "$(PROOF_TREE_WORKERS)"

.PHONY: reference-proof-tree
reference-proof-tree: lean ## Emit a proof-tree certificate via the pure-Python reference search and verify it with Lean
	@set -eu; \
	mkdir -p "$$(dirname "$(REF_PROOF_TREE_OUT)")"; \
	python3 reference_search.py --bound "$(REF_PROOF_TREE_BOUND)" --output "$(REF_PROOF_TREE_OUT)"; \
	python3 verify_cert.py --proof-tree "$(REF_PROOF_TREE_OUT)"

.PHONY: help
help: ## Display available targets and descriptions
	@grep -E '^[a-zA-Z0-9_-]+:.*##' $(MAKEFILE_LIST) | awk 'BEGIN {FS = ":.*##[ ]*"}; {printf "%-18s %s\n", $$1, $$2}'

THEOREM ?=
FILE ?=
AUDIT_IS_TARGETED := $(strip $(THEOREM)$(FILE))
AUDIT_DEPS := $(if $(AUDIT_IS_TARGETED),,verification-lib)
AUDIT_ARGS := $(strip $(foreach t,$(THEOREM),--theorem "$(t)") $(foreach f,$(FILE),--file "$(f)"))

.PHONY: audit
audit: $(AUDIT_DEPS) ## Run safety and proof audit checks (supports optional THEOREM=... and FILE=... filters)
	python3 auditor.py$(if $(AUDIT_ARGS), $(AUDIT_ARGS),)

.PHONY: check
check: check-core check-python check-paper site-check ## Runs check-core, check-python, check-paper, and site-check targets

RUST_COV_IGNORE_REGEX := (ffi_generated|schema_generated)\.rs$$

.PHONY: check-core
check-core: ## Runs Rust formatting and Clippy, and Lean formatting
	cargo fmt --check
	cargo clippy --workspace --all-targets -- -D warnings
	cargo clippy -p verification-lib --features cli,signing --all-targets -- -D warnings
	cargo clippy -p verification-lib --features python,signing --all-targets -- -D warnings
	cargo clippy -p ualbf_engine --no-default-features --all-targets -- -D warnings
	cargo clippy -p ualbf_engine --features lattice --all-targets -- -D warnings
	cargo llvm-cov clean --profraw-only
	cargo llvm-cov --no-report --workspace
	cargo llvm-cov --no-report -p verification-lib --features cli,signing
	cargo llvm-cov report --summary-only --ignore-filename-regex "$(RUST_COV_IGNORE_REGEX)"
	cargo llvm-cov report --cobertura --output-path coverage.xml --ignore-filename-regex "$(RUST_COV_IGNORE_REGEX)"
	mkdir -p target
	cargo llvm-cov report --json --summary-only --output-path target/rust-coverage-summary.json --ignore-filename-regex "$(RUST_COV_IGNORE_REGEX)"
	python3 scripts/check_coverage_gates.py --rust-summary target/rust-coverage-summary.json
ifeq ($(SKIP_LEAN_FMT),1)
	@echo "Skipping ./scripts/check_lean_fmt.sh (SKIP_LEAN_FMT=1)"
else
	./scripts/check_lean_fmt.sh
endif
	./scripts/check-code-quality.sh

.PHONY: verify-prebuilt-verification-lib
verify-prebuilt-verification-lib:
	@echo "Skipping verification-lib build (SKIP_VERIFICATION_LIB=1)"
	@if [ ! -f ./verification_lib.so ]; then \
		echo "Error: ./verification_lib.so not found; run 'make verification-lib' first or omit SKIP_VERIFICATION_LIB=1." >&2; \
		exit 1; \
	fi
	@python3 -c "import os, sys; sys.path.insert(0, '.'); import verification_lib; expected = os.path.realpath('./verification_lib.so'); actual = os.path.realpath(getattr(verification_lib, '__file__', '')); assert actual == expected, f'Imported verification_lib from {actual}, expected {expected}'"

.PHONY: check-python
check-python: $(VERIFICATION_LIB_DEPS) ## Runs Python style checks, type-checking, doc validation, and unit tests
ifeq ($(SKIP_LITERALS_CHECK),1)
	python3 scripts/check_python_quality.py --skip-literals
else
	python3 scripts/check_python_quality.py
endif

.PHONY: check-paper
check-paper: $(VERIFICATION_LIB_DEPS) ## Verifies paper unit tests and LaTeX macro synchronization
	python3 scripts/verify_paper_sync.py

.PHONY: export-site-data
export-site-data: ## Export deterministic site-data/verified_claims.json bundle
	python3 scripts/export_site_data.py

.PHONY: verify-site-data
verify-site-data: ## Verify site-data/verified_claims.json matches authoritative manifests
	python3 scripts/export_site_data.py --check

.PHONY: refresh-tcb-hashes
refresh-tcb-hashes: ## Refresh proof_manifest.json TCB hashes and site-data/verified_claims.json
	cargo build --release --features signing,cli -p verification-lib --bin verification_cli
	python3 -c 'import json; from auditor_lib.manifest import _populate_bindings, _populate_tcb_files, _compute_tcb_hashes; p="proof_manifest.json"; m=json.load(open(p, encoding="utf-8")); failures=[]; _populate_bindings(m, ".", ".", lambda c, d=None: failures.append((c, d))); assert not failures, f"Binding refresh failed: {failures}"; _populate_tcb_files(m, "."); m["verified_logic_hash"]="0"*64; f=open(p, "w", encoding="utf-8"); json.dump(m, f, indent=2); f.write("\n"); f.close(); _compute_tcb_hashes(m, "."); f=open(p, "w", encoding="utf-8"); json.dump(m, f, indent=2); f.write("\n"); f.close()'
	python3 scripts/export_site_data.py

.PHONY: site-build
site-build: ## Build the Astro Islands static research site in ../site
	@set -eu; \
	proof_manifest="$(CURDIR)/proof_manifest.json"; \
	bounds_manifest="$(CURDIR)/bounds_manifest.json"; \
	cd ../site; \
	if [ ! -d node_modules ]; then npm ci; fi; \
	UALBF_PROOF_MANIFEST_PATH="$$proof_manifest" UALBF_BOUNDS_MANIFEST_PATH="$$bounds_manifest" npm run build

.PHONY: site-dev
site-dev: ## Run the Astro local development server for ../site
	@set -eu; \
	proof_manifest="$(CURDIR)/proof_manifest.json"; \
	bounds_manifest="$(CURDIR)/bounds_manifest.json"; \
	cd ../site; \
	if [ ! -d node_modules ]; then npm ci; fi; \
	UALBF_PROOF_MANIFEST_PATH="$$proof_manifest" UALBF_BOUNDS_MANIFEST_PATH="$$bounds_manifest" npm run dev

.PHONY: site-check
site-check: site-build ## Validate static site (Biome, Astro/TS typecheck, links, manifests, static budgets)
	@set -eu; \
	proof_manifest="$(CURDIR)/proof_manifest.json"; \
	bounds_manifest="$(CURDIR)/bounds_manifest.json"; \
	(cd ../site && npm run lint); \
	(cd ../site-audit && npm run lint); \
	(cd ../site && npm run typecheck); \
	(cd ../site && UALBF_PROOF_MANIFEST_PATH="$$proof_manifest" UALBF_BOUNDS_MANIFEST_PATH="$$bounds_manifest" npm run check); \
	(cd ../site && npm run check:static)

.PHONY: verify-sync
verify-sync: $(VERIFICATION_LIB_DEPS) ## Verify generated specifications alignment and workspace cleanliness
	./scripts/export_lean_specs.py
	python3 auditor.py
	python3 scripts/export_site_data.py
	@if [ -n "$$(git status --porcelain --untracked-files=no)" ]; then \
		echo "Error: Workspace is dirty after regenerating specifications!"; \
		echo "Out of sync files:"; \
		git status --porcelain --untracked-files=no; \
		echo "To resolve, run:"; \
		echo "  make verify-sync && git add . && git commit -m \"chore: sync generated specifications\""; \
		exit 1; \
	fi


.PHONY: verification-lib
verification-lib: ## Build and stage the native verification_lib Python extension
	cd verification-lib && cargo build --release --features python,signing
	@set -eu; \
	src=""; \
	for candidate in \
		"$${CARGO_TARGET_DIR:+$${CARGO_TARGET_DIR}/release/libverification_lib.so}" \
		"$${CARGO_TARGET_DIR:+$${CARGO_TARGET_DIR}/release/libverification_lib.dylib}" \
		"target/release/libverification_lib.so" \
		"target/release/libverification_lib.dylib" \
		"verification-lib/target/release/libverification_lib.so" \
		"verification-lib/target/release/libverification_lib.dylib" \
		"../target/release/libverification_lib.so" \
		"../target/release/libverification_lib.dylib"; do \
		if [ -n "$$candidate" ] && [ -f "$$candidate" ]; then \
			src="$$candidate"; \
			break; \
		fi; \
	done; \
	if [ -z "$$src" ]; then \
		echo "Error: compiled verification_lib shared library not found after cargo build." >&2; \
		exit 1; \
	fi; \
	cp -f "$$src" ./verification_lib.so; \
	python3 -c "import os, sys; sys.path.insert(0, '.'); import verification_lib; expected = os.path.realpath('./verification_lib.so'); actual = os.path.realpath(getattr(verification_lib, '__file__', '')); assert actual == expected, f'Imported verification_lib from {actual}, expected {expected}'"

.PHONY: lean-cache
lean-cache: ## Fetch precompiled Mathlib4 .olean cache (non-fatal if offline)
	cd lean4-proofs && lake exe cache get || true

.PHONY: lean
lean: verification-lib ## Build only Lean (fetches Mathlib cache on first build)
	./scripts/export_lean_specs.py
ifneq ($(SKIP_LEAN_CACHE),1)
	@if [ ! -d lean4-proofs/.lake/build ]; then \
		echo "Fetching precompiled Mathlib cache (set SKIP_LEAN_CACHE=1 to skip)..."; \
		(cd lean4-proofs && lake exe cache get) || echo "Warning: lake exe cache get failed; falling back to building Mathlib from source."; \
	fi
endif
	cd lean4-proofs && lake build UALBF UALBF:static validator

.PHONY: rust
rust: lean ## Build only Rust (requires prior `make lean`)
	./scripts/export_lean_specs.py
	python3 auditor.py
	echo "Building WITH signing capabilities (Verified Build)"; \
	cd rust-engine && cargo build --release --features signing;


.PHONY: clean
clean: ## Clean Lean, Rust, and verification_lib build artifacts
	@if command -v lake >/dev/null 2>&1; then (cd lean4-proofs && lake clean); fi
	cd rust-engine && cargo clean
	cd verification-lib && cargo clean
	rm -rf verification-lib/target
	rm -f ./verification_lib.so
