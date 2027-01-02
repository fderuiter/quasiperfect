import Quasiperfect.Kernel.Div3Omega8Verifier
import QuasiperfectCerts.Div3Omega8CertAssembly
import QuasiperfectCerts.PrasadSunithaCert
/-! Pure-kernel sharded certificate theorem for `3 ∣ N, ω(N) = 7` outside the
    explicitly isolated high-exponent Fermat-stem predicate `FermatStemHighExp N`.
    All 79 shard modules (`Div3Omega8CertShard0..78`) and `Div3Omega8CertAssembly`
    are Mathlib-free and verified strictly by Lean 4 kernel reduction (zero `sorry`,
    zero `native_decide`). -/

namespace UALBF.QPN.Div3Omega8.Div3Omega8Cert

open UALBF.QPN.Div3Omega8

/-- Conditional pure-kernel machine-checked lower bound: every 3-divisible quasiperfect
    number outside the isolated high-exponent Fermat-stem predicate `FermatStemHighExp N`
    has at least `8` distinct prime factors. -/
@[ualbf_conjectural_theorem]
theorem qpn_div_3_omega_ge_8_outside_fermat_high_exp {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hnot : ¬ FermatStemHighExp N) :
    8 ≤ N.primeFactors.card := by
  have hge7 : 7 ≤ N.primeFactors.card := UALBF.QPN.PrasadSunitha.qpn_omega_bound h_qpn
  have hne7 : N.primeFactors.card ≠ 7 :=
    checkDiv3Omega8_conditional_sound rootSkeleton shardSpecs shardMap cert_ok N h_qpn h3 hnot
  omega

/-- Unconditional pure-kernel machine-checked lower bound: every quasiperfect number
    divisible by `3` and not divisible by `5` has at least `8` distinct prime factors.
    Since `FermatStemHighExp N` requires `5 ∈ N.primeFactors`, `¬(5 ∣ N)` immediately
    discharges `¬ FermatStemHighExp N`. -/
@[ualbf_core_theorem]
theorem qpn_div_3_not_div_5_omega_ge_8 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) :
    8 ≤ N.primeFactors.card := by
  apply qpn_div_3_omega_ge_8_outside_fermat_high_exp h_qpn h3
  intro hferm
  exact h5 (Nat.dvd_of_mem_primeFactors hferm.2.2.1)

/-- Certified 7-prime branch state closed by prefix-aware `LeafReason.omegaCeiling` (`m = 1`
    unfixed prime `19^20` over fixed 6-prime prefix `{3^4, 5^6, 7^4, 11^4, 13^6, 17^2}`). -/
def prefixOmegaCeilingState : PartitionState :=
  { entries :=
      [{ p := 19, e := 20, fixed := false }, { p := 17, e := 2, fixed := true },
       { p := 13, e := 6, fixed := true }, { p := 11, e := 4, fixed := true },
       { p := 7, e := 4, fixed := true }, { p := 5, e := 6, fixed := true },
       { p := 3, e := 4, fixed := true }]
    lastP := 19
    rem := 0 }

theorem prefixOmegaCeiling_cert_ok : checkLeaf .omegaCeiling prefixOmegaCeilingState = true := by
  decide

/-- Pure-kernel refutation of `prefixOmegaCeilingState` via `LeafReason.omegaCeiling`. -/
theorem prefixOmegaCeiling_branch_refuted {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hs : ValidState N prefixOmegaCeilingState) : False :=
  checkLeaf_sound h_qpn h3 hs prefixOmegaCeiling_cert_ok

/-- Certified partial-prefix branch state (`rem = 1`, `5^30 ‖ N`, `3^4 ‖ N`) closed by
    generalized `LeafReason.cofactorPowDvd`. -/
def partialCofactorPowDvdState : PartitionState :=
  { entries := [{ p := 5, e := 30, fixed := true }, { p := 3, e := 4, fixed := true }]
    lastP := 5
    rem := 1 }

theorem partialCofactorPowDvd_cert_ok :
    checkLeaf (.cofactorPowDvd 0) partialCofactorPowDvdState = true := by
  decide

/-- Pure-kernel refutation of `partialCofactorPowDvdState` via `LeafReason.cofactorPowDvd`. -/
theorem partialCofactorPowDvd_branch_refuted {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hs : ValidState N partialCofactorPowDvdState) : False :=
  checkLeaf_sound h_qpn h3 hs partialCofactorPowDvd_cert_ok

/-- Direct `m = 2` frontier branch state (`3^4 * 5^6 ‖ N, 7^42 ∣ N, rem = 1`) closed by
    `LeafReason.omegaCeiling` via `O(A^8 / g^2)` (`≤ 2.39 × 10^41`). Backed by
    `div3Omega8_frontier_pruning_ok` from `Div3Omega8CertShard78` / `Div3Omega8CertAssembly`. -/
def gapPreservingM2OmegaCeilingState : PartitionState :=
  frontierM2OmegaCeilingState

theorem gapPreservingM2OmegaCeiling_cert_ok :
    checkLeaf .omegaCeiling gapPreservingM2OmegaCeilingState = true := by
  have h := div3Omega8_frontier_pruning_ok.1
  unfold checkConditionalShardTree at h
  exact h

theorem gapPreservingM2OmegaCeiling_branch_refuted {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hs : ValidState N gapPreservingM2OmegaCeilingState) : False :=
  checkLeaf_sound h_qpn h3 hs gapPreservingM2OmegaCeiling_cert_ok

/-- Direct `m = 2` partial-prefix branch state (`rem = 1`, `5^12 ‖ N`, `3^4 ‖ N`) closed by
    `LeafReason.cofactorPowDvd`, strictly tighter than the recursive `5^18` threshold. Backed by
    `div3Omega8_frontier_pruning_ok` from `Div3Omega8CertShard78` / `Div3Omega8CertAssembly`. -/
def gapPreservingCofactorPowDvdState : PartitionState :=
  frontierCofactorPowDvdState

theorem gapPreservingCofactorPowDvd_cert_ok :
    checkLeaf (.cofactorPowDvd 0) gapPreservingCofactorPowDvdState = true := by
  have h := div3Omega8_frontier_pruning_ok.2
  unfold checkConditionalShardTree at h
  exact h

theorem gapPreservingCofactorPowDvd_branch_refuted {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hs : ValidState N gapPreservingCofactorPowDvdState) : False :=
  checkLeaf_sound h_qpn h3 hs gapPreservingCofactorPowDvd_cert_ok

end UALBF.QPN.Div3Omega8.Div3Omega8Cert
