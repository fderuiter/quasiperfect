import Quasiperfect.Kernel.Soundness.Context
import Quasiperfect.Kernel.Soundness.LeafModular
import Quasiperfect.Kernel.Soundness.LeafAbundancy
import Quasiperfect.Kernel.Soundness.Leaves
import Quasiperfect.Kernel.Soundness.Tree
/-!
# UALBF Proof-Tree Certificate Soundness (Public Facade)

Thin public facade re-exporting the global certificate soundness theorems from
the modular `UALBF.Certificate.Soundness.*` submodules:
- `UALBF.Certificate.Soundness.Context`: Pure-Init normalization, arithmetic helpers, and `CtxHolds`
- `UALBF.Certificate.Soundness.LeafModular`: Modular and local leaf refutation rules
- `UALBF.Certificate.Soundness.LeafAbundancy`: Abundancy, structural, and terminal leaf refutation rules
- `UALBF.Certificate.Soundness.Leaves`: Concise `checkLeaf_sound` dispatcher
- `UALBF.Certificate.Soundness.Tree`: Unified tree-traversal and sharded compositional soundness

Zero new axioms and zero `sorry`s are introduced.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate

/--
  Parameterized Global Soundness Theorem for the UALBF Proof-Tree Certificate Checker
  (instantiated unconditionally in `QuasiperfectCerts/PrasadSunithaCert.lean`).
-/
theorem checkCert_sound_of_omega (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  Tree.checkCert_sound_of_omega h_omega tree bound h

/--
  Parameterized Global Compositional Soundness Theorem for Sharded Proof-Tree Certificate Bundles
  (instantiated unconditionally in `QuasiperfectCerts/PrasadSunithaCert.lean`).
-/
theorem checkShardedCert_sound_of_omega (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (h : checkShardedCert root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  Tree.checkShardedCert_sound_of_omega h_omega root bound specs shards h

end UALBF.Certificate.Soundness
