import Quasiperfect.Kernel.ReflectiveCertSoundness.Entries
import Quasiperfect.Kernel.ReflectiveCertSoundness.ExpWitness
import Quasiperfect.Kernel.ReflectiveCertSoundness.Bounds
import Quasiperfect.Kernel.ReflectiveCertSoundness.Sweep
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor
/-!
# Shared Soundness Library for QPN Reflective Verifiers (Public Facade)

Thin public facade re-exporting all shared soundness lemmas from the modular
`Quasiperfect.Kernel.ReflectiveCertSoundness.*` submodules:
- `Entries`: `ValidEntries`, product bounds, `updateEntry`, and canonical Cattaneo mod-8 soundness
- `ExpWitness`: canonical `checkExpWitness_sound`, `checkEvenRange_sound`, `checkExpGap_sound`
- `Bounds`: abundancy, range, modular, and Euler-tail bounds
- `Sweep`: wheel-sweep and multilinear-lift soundness

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/
