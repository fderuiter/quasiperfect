# Security Policy

## Scope

UALBF's mathematical Trusted Computing Base (TCB) consists strictly of Lean 4 and Mathlib4. Security and soundness reports are especially relevant for:

- Soundness bugs or unintended axioms in `NumberTheory/`, `Quasiperfect/`, `QuasiperfectCerts/`, or `Search/`
- Manifest export or proof-checking bypasses in `Search/ExportManifest.lean`
- Supply-chain or workflow permission issues in `.github/workflows/` or `.github/actions/`

See [ualbf-project/TCB.md](ualbf-project/TCB.md) for the exact boundaries between the Lean 4 kernel TCB and non-TCB supporting tooling.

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
