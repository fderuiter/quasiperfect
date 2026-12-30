import Quasiperfect.AbundancyBound.Core
import Quasiperfect.AbundancyBound.HeadProducts
import Quasiperfect.AbundancyBound.CorrectionBounds
import Quasiperfect.AbundancyBound.TotientWindows
import Quasiperfect.AbundancyBound.SubPartitionDiv33
import Quasiperfect.AbundancyBound.SubPartitionCoprime
import Quasiperfect.AbundancyBound.StarvationCore
import Quasiperfect.AbundancyBound.Fixed64Ceiling
import Quasiperfect.AbundancyBound.StarvationPruning
import Quasiperfect.AbundancyBound.HeadMod9
import Quasiperfect.AbundancyBound.HeadMod9Bounds

/-!
# QPN Abundancy Bound — Re-Export Facade

Re-exports the modularized abundancy bound library in `Quasiperfect/AbundancyBound/`:
- `Core`, `HeadProducts`, `CorrectionBounds`, `TotientWindows`: Correction factors and
  partitioned totient geometric windows.
- `SubPartitionDiv33`, `SubPartitionCoprime`: Layer 2 sub-partition Euler ceilings.
- `StarvationCore`, `Fixed64Ceiling`, `StarvationPruning`: Static suffix bounds, Fixed64
  ceiling soundness, and omitted-tail starvation pruning.
- `HeadMod9`, `HeadMod9Bounds`: Mod-9 (`N % 9 ∈ {1, 7}`) 1-exempt-prime head-product ceilings.
-/
