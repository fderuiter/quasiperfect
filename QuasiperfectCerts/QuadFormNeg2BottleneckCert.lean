import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import QuasiperfectCerts.QuadFormNeg2BottleneckCertAssembly

/-!
# Certified `QuadFormNeg2Cert` Bottleneck Prefix Theorems (`3^4 * 5^6` Prefixes)

Instantiates `Quasiperfect.Kernel.QuadFormNeg2CertVerifier` with the 13 zero-Mathlib
pure-kernel `decide` certificates assembled in
`QuasiperfectCerts.QuadFormNeg2BottleneckCertAssembly`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.QuadFormNeg2BottleneckCerts

open UALBF
open UALBF.Certificate.QuadFormNeg2Cert

/-! ### Part 1: CRT Lower-Bound Theorems (`1125`, `19125`, `46125`, `784125`) -/

/-- Pure-kernel lower bound for `3^4 * 5^6 ‖ n`: `147191446766390625 ≤ n` (`1.472 × 10^17`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_prefix_1125 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 1125 ^ 2 ∣ n) (h_cop : Nat.Coprime 1125 (n / 1125 ^ 2)) :
    147191446766390625 ≤ n := by
  have h := checkQuadFormNeg2Cert_lower_bound_sound certPrefix1125_valid n h_qpn h_dvd h_cop
  omega

/-- Pure-kernel lower bound for `3^4 * 5^6 * 17^2 ‖ n`:
    `106529059985172135121265625 ≤ n` (`1.065 × 10^26`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_prefix_19125 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 19125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 19125 (n / 19125 ^ 2)) :
    106529059985172135121265625 ≤ n := by
  have h := checkQuadFormNeg2Cert_lower_bound_sound certPrefix19125_valid n h_qpn h_dvd h_cop
  omega

/-- Pure-kernel lower bound for `3^4 * 5^6 * 41^2 ‖ n`:
    `90232621776527993984390625 ≤ n` (`9.023 × 10^25`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_prefix_46125 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 46125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 46125 (n / 46125 ^ 2)) :
    90232621776527993984390625 ≤ n := by
  have h := checkQuadFormNeg2Cert_lower_bound_sound certPrefix46125_valid n h_qpn h_dvd h_cop
  omega

/-- Pure-kernel lower bound for `3^4 * 5^6 * 17^2 * 41^2 ‖ n`:
    `7336501866354321591803733892640625 ≤ n` (`7.337 × 10^33`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_prefix_784125 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 784125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 784125 (n / 784125 ^ 2)) :
    7336501866354321591803733892640625 ≤ n := by
  have h := checkQuadFormNeg2Cert_lower_bound_sound certPrefix784125_valid n h_qpn h_dvd h_cop
  omega

/-! ### Part 2: Coprimality Obstruction Theorems (`7875`, `34875`) -/

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 7^2 ‖ n` (`m₀ = 7875`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_7875 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 7875 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 7875 (n / 7875 ^ 2)) : False :=
  checkQuadFormNeg2Cert_coprime_obstruction_sound certPrefix7875_valid n h_qpn h_dvd h_cop

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 31^2 ‖ n` (`m₀ = 34875`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_34875 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 34875 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 34875 (n / 34875 ^ 2)) : False :=
  checkQuadFormNeg2Cert_coprime_obstruction_sound certPrefix34875_valid n h_qpn h_dvd h_cop

/-! ### Part 3: Mod-8 Obstruction Theorems (`q ∈ {11, 13, 19, 23, 29, 37, 43}`) -/

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 11^2 ‖ n` (`m₀ = 12375`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_12375 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 12375 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 12375 (n / 12375 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix12375_valid n h_qpn h_dvd h_cop

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 13^2 ‖ n` (`m₀ = 14625`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_14625 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 14625 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 14625 (n / 14625 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix14625_valid n h_qpn h_dvd h_cop

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 19^2 ‖ n` (`m₀ = 21375`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_21375 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 21375 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 21375 (n / 21375 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix21375_valid n h_qpn h_dvd h_cop

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 23^2 ‖ n` (`m₀ = 25875`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_25875 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 25875 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 25875 (n / 25875 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix25875_valid n h_qpn h_dvd h_cop

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 29^2 ‖ n` (`m₀ = 32625`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_32625 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 32625 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 32625 (n / 32625 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix32625_valid n h_qpn h_dvd h_cop

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 37^2 ‖ n` (`m₀ = 41625`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_41625 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 41625 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 41625 (n / 41625 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix41625_valid n h_qpn h_dvd h_cop

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 43^2 ‖ n` (`m₀ = 48375`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_48375 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 48375 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 48375 (n / 48375 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix48375_valid n h_qpn h_dvd h_cop

/-- Combined Layer 3 proof of all 9 exact-prefix `3^4 * 5^6 * q^2` obstruction refutations. -/
theorem quadFormNeg2_obstructed_primes_refuted : QuadFormNeg2ObstructedPrimesRefuted :=
  ⟨no_qpn_exact_prefix_7875, no_qpn_exact_prefix_12375, no_qpn_exact_prefix_14625,
   no_qpn_exact_prefix_21375, no_qpn_exact_prefix_25875, no_qpn_exact_prefix_32625,
   no_qpn_exact_prefix_34875, no_qpn_exact_prefix_41625, no_qpn_exact_prefix_48375⟩

end UALBF.Certificate.QuadFormNeg2BottleneckCerts
