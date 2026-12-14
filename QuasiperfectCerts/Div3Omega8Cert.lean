import Quasiperfect.Kernel.Div3Omega8Verifier
import Quasiperfect.PrasadSunitha
import QuasiperfectCerts.Div3Omega8CertAssembly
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

end UALBF.QPN.Div3Omega8.Div3Omega8Cert
