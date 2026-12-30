import Search.ZSqrt2Hunter.Factoring
import Search.ZSqrt2Hunter.LLL
import Search.ZSqrt2Hunter.Pipeline

/-!
# `ℤ[√-2]` Lattice Hunter and Certified Prefix Pipeline — Re-Export Facade

Re-exports the modularized hunter in `Search/ZSqrt2Hunter/`:
- `Search.ZSqrt2Hunter.Factoring`: Exact rationals, modular arithmetic, certified factoring,
  and norm-split residue pinning.
- `Search.ZSqrt2Hunter.LLL`: Exact-rational LLL reduction, integer polynomial root isolation,
  and Coppersmith lattices.
- `Search.ZSqrt2Hunter.Pipeline`: Prefix analysis, raycasting, JSON/Lean certificate emission,
  CLI entrypoint, and regression tests.
-/
