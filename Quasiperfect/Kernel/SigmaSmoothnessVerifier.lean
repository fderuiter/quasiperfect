import Quasiperfect.Kernel.SigmaSmoothnessVerifier.FactorBounds
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck331
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck367
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.RangeCert
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.RangeCert331
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.RangeCert367
/-!
# Soundness Verifier Facade for Pure-Kernel `P^+(σ(N))` Smoothness Exclusion

Thin root facade re-exporting the modular pure-kernel verifier submodules:
- `Quasiperfect.Kernel.SigmaSmoothnessVerifier.FactorBounds`
- `Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck`
- `Quasiperfect.Kernel.SigmaSmoothnessVerifier.RangeCert`

Wired into `Quasiperfect.Kernel.RefutationTree.Soundness` via the parameterized
`LeafPlugin.sigmaSmoothnessRange` soundness bridges.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/
