import Quasiperfect.Kernel.Div15Omega20Verifier.Sweeps
import Quasiperfect.Kernel.Div15Omega20Verifier.EulerExclusion
import Quasiperfect.Kernel.Div15Omega20Verifier.PairRefutation
import Quasiperfect.Kernel.Div15Omega20Verifier.Master
/-!
# Soundness of Pure-Kernel Mod-24 Reflective Quadratic Refutation (`15 ∣ N`, `Ω(N) = 20`)

Thin root facade re-exporting the modular soundness submodules under
`Quasiperfect/Kernel/Div15Omega20Verifier/`. All 14 `by decide` certificate
sweeps are isolated in Layer 3 under `QuasiperfectCerts/Div15Omega20Cert.lean`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/
