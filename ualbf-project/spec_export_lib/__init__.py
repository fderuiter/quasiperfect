"""Internal subpackage for UALBF specification code generation and synchronization."""

SPEC_FILES: list[str] = [
    "rust-engine/src/schema_generated.rs",
    "lean4-proofs/schema_generated.h",
    "lean4-proofs/include/verification_lib.h",
    "lean4-proofs/UALBF/Engine/SearchState.lean",
    "lean4-proofs/UALBF/FFI_generated.lean",
    "rust-engine/src/ffi_generated.rs",
    "rust-engine/src/manifest_constants.rs",
    "rust-engine/src/manifest_constants.h",
    "lean4-proofs/UALBF/ManifestConstants.lean",
    "../README.md",
    "../docs/assets/hero-mark.svg",
    "../docs/assets/architecture-tcb.svg",
    "../docs/assets/social-preview.svg",
    "TODO.md",
    "TCB.md",
    "ENV_REFERENCE.md",
]
