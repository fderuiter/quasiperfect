import NumberTheory.QAdicConservation.Conservation
import NumberTheory.QAdicConservation.ModularValuation

/-!
# Global `q`-adic Valuation Conservation and Modular Valuation Criteria — Re-Export Module

Re-exports the modularized pure Layer 1 `q`-adic conservation and linear-form
valuation library in `NumberTheory/QAdicConservation/` (namespace
`NumberTheory.QAdicConservation`):
- `NumberTheory.QAdicConservation.Conservation`: global `q`-adic valuation
  conservation, finset elimination helpers, odd-prime and 2-adic unique-prime
  exponent structure templates, `v_q ≥ 2` LTE structure dichotomy, active-prime
  cardinality cap, and general prime `v_q = 0` exclusion template.
- `NumberTheory.QAdicConservation.ModularValuation`: general `k`-th modular
  valuation equivalences for arbitrary linear forms `a * N + b` with `¬ (q ∣ a)`,
  specializations to `2 * N + 1`, and backward-compatible corollaries at `v_q = 0`,
  `v_q = 1`, `mod 9`, and `mod 27`.
-/
