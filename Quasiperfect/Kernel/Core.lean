import Quasiperfect.Kernel.Core.Context
import Quasiperfect.Kernel.Core.Leaves
import Quasiperfect.Kernel.Core.Tree
/-!
# UALBF Pure-Kernel Proof-Tree Certificate Core (Facade)

Thin zero-Mathlib re-export facade for the modular certificate core:
- `Quasiperfect.Kernel.Core.Context`: primality, `FactorCert` suffix sums, `BranchCtx`, Euler ceilings
- `Quasiperfect.Kernel.Core.Leaves`: `checkLeaf` and modular/abundancy leaf checkers
- `Quasiperfect.Kernel.Core.Tree`: unified `checkRefutationTreeWith` over `UALBF.Kernel.RefutationTree`
-/
