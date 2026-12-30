import NumberTheory.FarkasLP.Core
import NumberTheory.FarkasLP.Soundness

/-!
# Pure-Kernel Farkas-Dual LP Refutation — Re-Export Module (Layer 1)

Re-exports the zero-Mathlib exact-rational Farkas-dual LP core and real-valued
soundness proofs in `NumberTheory/FarkasLP/`:
- `NumberTheory.FarkasLP.Core`: zero-Mathlib `QNum`, `LinearConstraint`,
  `FarkasCert`, and pure-kernel `checkFarkasCert`.
- `NumberTheory.FarkasLP.Soundness`: `QNum.toReal` soundness and
  `checkFarkasCert_sound` over `ℝ`.
-/
