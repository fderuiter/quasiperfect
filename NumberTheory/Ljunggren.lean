import NumberTheory.Ljunggren.Pell
import NumberTheory.Ljunggren.OddExponent
import NumberTheory.Ljunggren.FermatDescent
import NumberTheory.Ljunggren.Pell2
import NumberTheory.Ljunggren.EvenExponent
import NumberTheory.Ljunggren.HigherPower

/-!
# General Ljunggren's Theorem (1943) — Re-Export Module

Re-exports the modularized Ljunggren library in `NumberTheory/Ljunggren/`:
- `NumberTheory.Ljunggren.Pell`: Generalized Pell sequences `(pellX, pellY)` and `(pellU, pellV)`.
- `NumberTheory.Ljunggren.OddExponent`: General integer-base odd-exponent theorem and prime-power corollaries.
- `NumberTheory.Ljunggren.FermatDescent`: Fermat's infinite descent on `u^4 - v^4 = w^2`.
- `NumberTheory.Ljunggren.Pell2`: Negative Pell-2 sequence `(pellH, pellP)` and descent.
- `NumberTheory.Ljunggren.EvenExponent`: Full even-exponent theorem (`x = 7, k = 2, y = 20`) and
  unified general integer-base theorem (`(x^n - 1)/(x - 1) = y^2 ↔ (3, 5, 11) ∨ (7, 4, 20)`).
- `NumberTheory.Ljunggren.HigherPower`: Proven classical higher-power subcases via `Zsqrtd (-1)` UFD descent.
-/
