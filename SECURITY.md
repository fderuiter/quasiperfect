# Security Policy

## Scope

UALBF includes a Trusted Computing Base (TCB) for formal proof checking, Ed25519 certificate signing and verification, and C-FFI bindings between Lean 4 and Rust. Security and soundness reports are especially relevant for:

- Soundness bugs or unintended axioms in `ualbf-project/lean4-proofs/`
- Forgery, bypass, or signature validation flaws in `ualbf-project/verify_cert.py` or `ualbf-project/verification-lib/`
- Memory safety or undefined behavior across the Lean-to-Rust C-FFI boundary
- Supply-chain or workflow permission issues in `.github/workflows/` or `.github/actions/`

See [ualbf-project/TCB.md](ualbf-project/TCB.md) for the exact boundaries between trusted verifiers and untrusted search producers.

## Supported Versions

Security and soundness fixes are applied to the `main` branch.

## Reporting a Vulnerability

Please report suspected security vulnerabilities or soundness bypasses privately using GitHub Security Advisories for this repository:

- Open a private report at [https://github.com/fderuiter/quasiperfect/security/advisories/new](https://github.com/fderuiter/quasiperfect/security/advisories/new)

Include:

1. A concise description of the issue and affected files or commands.
2. Minimal reproduction steps or a failing certificate/proof input.
3. Any suggested fix or mitigation if known.

Do not open a public issue for an undisclosed vulnerability or verification bypass. Maintainers will acknowledge reports and coordinate a fix before public disclosure.
