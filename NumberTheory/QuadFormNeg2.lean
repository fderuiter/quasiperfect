import NumberTheory.QuadFormNeg2.NormSplit
import NumberTheory.QuadFormNeg2.Reciprocity
import NumberTheory.QuadFormNeg2.Hensel
import NumberTheory.QuadFormNeg2.Residues

/-!
# Quadratic Form `2m² + 1` and `ℤ[√(-2)]` Norm-Split Theory — Re-Export Module

Re-exports the modularized Layer 1 quadratic-form library in `NumberTheory/QuadFormNeg2/`:
- `NumberTheory.QuadFormNeg2.NormSplit`: `ℤ[√(-2)]` factorization, coprimality, and global norm-split theorems.
- `NumberTheory.QuadFormNeg2.Reciprocity`: pure mod-8 quadratic reciprocity `(∃ r, q ∣ 2r² + 1) ↔ q % 8 = 1 ∨ 3`.
- `NumberTheory.QuadFormNeg2.Hensel`: elementary unique Hensel lifting and exact prime-power residue counts.
- `NumberTheory.QuadFormNeg2.Residues`: CRT multiplicativity, multiplier bijection, and exact global/multiplier residue counts.
-/
