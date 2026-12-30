import Quasiperfect.LargestPrimeFactor.Basic
import Quasiperfect.LargestPrimeFactor.ValuationClassification
import Quasiperfect.LargestPrimeFactor.AbundancyHelpers
import Quasiperfect.LargestPrimeFactor.Bound43

/-!
# Largest Prime Factor Bounds on `2N + 1` — Re-Export Facade

Re-exports the modularized largest prime factor library in `Quasiperfect/LargestPrimeFactor/`:
- `Quasiperfect.LargestPrimeFactor.Basic`: Largest/second/third/fourth prime factor
  definitions, valuation-driven Zsigmondy bounds, `P^+(2N+1) ≥ 19`, and conditional `≥ 43`.
- `Quasiperfect.LargestPrimeFactor.ValuationClassification`: Modular obstructions and
  `v_p(N) = 2` classification under `P^+(2N+1) < 43`.
- `Quasiperfect.LargestPrimeFactor.AbundancyHelpers`: `v_p(N) = 4` classification and
  abundancy geometric-tail helpers.
- `Quasiperfect.LargestPrimeFactor.Bound43`: Unconditional `P^+(2N+1) ≥ 43`.
-/
