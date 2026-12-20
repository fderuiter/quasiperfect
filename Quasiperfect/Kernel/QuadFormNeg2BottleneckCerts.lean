import Quasiperfect.Kernel.QuadFormNeg2CertVerifier

/-!
# Pure-Kernel `QuadFormNeg2Cert` Bottleneck Certificates for `3^4 * 5^6` Prefixes

Certifies all 13 audited `3^4 * 5^6` bottleneck prefixes (`m₀ = 3² * 5³ = 1125` and its
single- and double-prime extensions) via pure-kernel `decide` on `checkQuadFormNeg2Cert`:

1. **CRT lower-bound certificates (4 prefixes):**
   - `3^4 * 5^6` (`m₀ = 1125`, 4 residues): `147191446766390625 ≤ n` (`1.472 × 10^17`)
   - `3^4 * 5^6 * 17^2` (`m₀ = 19125`, 8 residues): `106529059985172135121265625 ≤ n` (`1.065 × 10^26`)
   - `3^4 * 5^6 * 41^2` (`m₀ = 46125`, 8 residues): `90232621776527993984390625 ≤ n` (`9.023 × 10^25`)
   - `3^4 * 5^6 * 17^2 * 41^2` (`m₀ = 784125`, 16 residues):
     `7336501866354321591803733892640625 ≤ n` (`7.337 × 10^33`)
2. **Coprimality obstruction certificates (2 prefixes):**
   - `3^4 * 5^6 * 7^2` (`m₀ = 7875`, shared prime `p = 3`)
   - `3^4 * 5^6 * 31^2` (`m₀ = 34875`, shared prime `p = 3`)
3. **Mod-8 obstruction certificates (7 prefixes):**
   - `3^4 * 5^6 * q^2` for `q ∈ {11, 13, 19, 23, 29, 37, 43}`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.QuadFormNeg2BottleneckCerts

open UALBF
open NumberTheory.PrimalityCert
open UALBF.Certificate.QuadFormNeg2Cert

/-! ### Part 1: CRT Lower-Bound Certificates (`1125`, `19125`, `46125`, `784125`) -/

/-- CRT lower-bound certificate for `3^4 * 5^6` (`m₀ = 1125`, `D = 2363251`, 4 residues). -/
def certPrefix1125 : QuadFormNeg2Cert :=
  .crtLowerBound 1125 2363251 341027
    { n := 1125, factors := [(3, 2), (5, 3)],
      primeCerts := [.smallPrime 3, .smallPrime 5] }
    { n := 2363251, factors := [(11, 2), (19531, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 19531] }
    [70, 7942]
    1573400
    [264434, 341027, 2022224, 2098817]

theorem certPrefix1125_valid : checkQuadFormNeg2Cert certPrefix1125 = true := by
  decide

/-- Pure-kernel lower bound for `3^4 * 5^6 ‖ n`: `147191446766390625 ≤ n` (`1.472 × 10^17`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_prefix_1125 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 1125 ^ 2 ∣ n) (h_cop : Nat.Coprime 1125 (n / 1125 ^ 2)) :
    147191446766390625 ≤ n := by
  have h := checkQuadFormNeg2Cert_lower_bound_sound certPrefix1125_valid n h_qpn h_dvd h_cop
  omega

/-- CRT lower-bound certificate for `3^4 * 5^6 * 17^2` (`m₀ = 19125`, 8 residues). -/
def certPrefix19125 : QuadFormNeg2Cert :=
  .crtLowerBound 19125 725518057 539675377
    { n := 19125, factors := [(3, 2), (5, 3), (17, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 17] }
    { n := 725518057, factors := [(11, 2), (307, 1), (19531, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 307, .smallPrime 19531] }
    [70, 54, 7942]
    262969473
    [14751120, 119954187, 185842680, 320547987,
     404970070, 539675377, 605563870, 710766937]

theorem certPrefix19125_valid : checkQuadFormNeg2Cert certPrefix19125 = true := by
  decide

/-- Pure-kernel lower bound for `3^4 * 5^6 * 17^2 ‖ n`:
    `106529059985172135121265625 ≤ n` (`1.065 × 10^26`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_prefix_19125 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 19125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 19125 (n / 19125 ^ 2)) :
    106529059985172135121265625 ≤ n := by
  have h := checkQuadFormNeg2Cert_lower_bound_sound certPrefix19125_valid n h_qpn h_dvd h_cop
  omega

/-- CRT lower-bound certificate for `3^4 * 5^6 * 41^2` (`m₀ = 46125`, 8 residues). -/
def certPrefix46125 : QuadFormNeg2Cert :=
  .crtLowerBound 46125 4071881473 205942229
    { n := 46125, factors := [(3, 2), (5, 3), (41, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 41] }
    { n := 4071881473, factors := [(11, 2), (1723, 1), (19531, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 1723, .smallPrime 19531] }
    [70, 534, 7942]
    1022980217
    [205942229, 231532640, 1557043017, 1994517886,
     2077363587, 2514838456, 3840348833, 3865939244]

theorem certPrefix46125_valid : checkQuadFormNeg2Cert certPrefix46125 = true := by
  decide

/-- Pure-kernel lower bound for `3^4 * 5^6 * 41^2 ‖ n`:
    `90232621776527993984390625 ≤ n` (`9.023 × 10^25`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_prefix_46125 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 46125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 46125 (n / 46125 ^ 2)) :
    90232621776527993984390625 ≤ n := by
  have h := checkQuadFormNeg2Cert_lower_bound_sound certPrefix46125_valid n h_qpn h_dvd h_cop
  omega

/-- CRT lower-bound certificate for `3^4 * 5^6 * 17^2 * 41^2` (`m₀ = 784125`, 16 residues). -/
def certPrefix784125 : QuadFormNeg2Cert :=
  .crtLowerBound 784125 1250067612211 109234346701
    { n := 784125, factors := [(3, 2), (5, 3), (17, 1), (41, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 17, .smallPrime 41] }
    { n := 1250067612211, factors := [(11, 2), (307, 1), (1723, 1), (19531, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 307, .smallPrime 1723, .smallPrime 19531] }
    [70, 54, 534, 7942]
    388565572319
    [109234346701, 148412321779, 157592145682, 185481959007,
     196770120760, 224659934085, 491486426468, 530664401546,
     719403210665, 758581185743, 1025407678126, 1053297491451,
     1064585653204, 1092475466529, 1101655290432, 1140833265510]

theorem certPrefix784125_valid : checkQuadFormNeg2Cert certPrefix784125 = true := by
  decide

/-- Pure-kernel lower bound for `3^4 * 5^6 * 17^2 * 41^2 ‖ n`:
    `7336501866354321591803733892640625 ≤ n` (`7.337 × 10^33`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_prefix_784125 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 784125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 784125 (n / 784125 ^ 2)) :
    7336501866354321591803733892640625 ≤ n := by
  have h := checkQuadFormNeg2Cert_lower_bound_sound certPrefix784125_valid n h_qpn h_dvd h_cop
  omega

/-! ### Part 2: Coprimality Obstruction Certificates (`7875`, `34875`) -/

/-- Coprimality obstruction certificate for `3^4 * 5^6 * 7^2` (`m₀ = 7875`, `p = 3`). -/
def certPrefix7875 : QuadFormNeg2Cert :=
  .coprimeObstruction 7875 134705307
    { n := 7875, factors := [(3, 2), (5, 3), (7, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7] }
    3 (.smallPrime 3)

theorem certPrefix7875_valid : checkQuadFormNeg2Cert certPrefix7875 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 7^2 ‖ n` (`m₀ = 7875`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_7875 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 7875 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 7875 (n / 7875 ^ 2)) : False :=
  checkQuadFormNeg2Cert_coprime_obstruction_sound certPrefix7875_valid n h_qpn h_dvd h_cop

/-- Coprimality obstruction certificate for `3^4 * 5^6 * 31^2` (`m₀ = 34875`, `p = 3`). -/
def certPrefix34875 : QuadFormNeg2Cert :=
  .coprimeObstruction 34875 2346708243
    { n := 34875, factors := [(3, 2), (5, 3), (31, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 31] }
    3 (.smallPrime 3)

theorem certPrefix34875_valid : checkQuadFormNeg2Cert certPrefix34875 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 31^2 ‖ n` (`m₀ = 34875`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_34875 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 34875 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 34875 (n / 34875 ^ 2)) : False :=
  checkQuadFormNeg2Cert_coprime_obstruction_sound certPrefix34875_valid n h_qpn h_dvd h_cop

/-! ### Part 3: Mod-8 Obstruction Certificates (`q ∈ {11, 13, 19, 23, 29, 37, 43}`) -/

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 11^2` (`m₀ = 12375`, `7 ∣ D`). -/
def certPrefix12375 : QuadFormNeg2Cert :=
  .mod8Obstruction 12375 314312383
    { n := 12375, factors := [(3, 2), (5, 3), (11, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 11] }
    7 (.smallPrime 7)

theorem certPrefix12375_valid : checkQuadFormNeg2Cert certPrefix12375 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 11^2 ‖ n` (`m₀ = 12375`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_12375 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 12375 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 12375 (n / 12375 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix12375_valid n h_qpn h_dvd h_cop

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 13^2` (`m₀ = 14625`, `61 ∣ D`). -/
def certPrefix14625 : QuadFormNeg2Cert :=
  .mod8Obstruction 14625 432474933
    { n := 14625, factors := [(3, 2), (5, 3), (13, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 13] }
    61 (.smallPrime 61)

theorem certPrefix14625_valid : checkQuadFormNeg2Cert certPrefix14625 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 13^2 ‖ n` (`m₀ = 14625`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_14625 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 14625 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 14625 (n / 14625 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix14625_valid n h_qpn h_dvd h_cop

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 19^2` (`m₀ = 21375`, `127 ∣ D`). -/
def certPrefix21375 : QuadFormNeg2Cert :=
  .mod8Obstruction 21375 900398631
    { n := 21375, factors := [(3, 2), (5, 3), (19, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 19] }
    127 (.smallPrime 127)

theorem certPrefix21375_valid : checkQuadFormNeg2Cert certPrefix21375 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 19^2 ‖ n` (`m₀ = 21375`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_21375 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 21375 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 21375 (n / 21375 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix21375_valid n h_qpn h_dvd h_cop

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 23^2` (`m₀ = 25875`, `7 ∣ D`). -/
def certPrefix25875 : QuadFormNeg2Cert :=
  .mod8Obstruction 25875 1306877803
    { n := 25875, factors := [(3, 2), (5, 3), (23, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 23] }
    7 (.smallPrime 7)

theorem certPrefix25875_valid : checkQuadFormNeg2Cert certPrefix25875 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 23^2 ‖ n` (`m₀ = 25875`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_25875 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 25875 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 25875 (n / 25875 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix25875_valid n h_qpn h_dvd h_cop

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 29^2` (`m₀ = 32625`, `13 ∣ D`). -/
def certPrefix32625 : QuadFormNeg2Cert :=
  .mod8Obstruction 32625 2058391621
    { n := 32625, factors := [(3, 2), (5, 3), (29, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 29] }
    13 (.smallPrime 13)

theorem certPrefix32625_valid : checkQuadFormNeg2Cert certPrefix32625 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 29^2 ‖ n` (`m₀ = 32625`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_32625 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 32625 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 32625 (n / 32625 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix32625_valid n h_qpn h_dvd h_cop

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 37^2` (`m₀ = 41625`, `7 ∣ D`). -/
def certPrefix41625 : QuadFormNeg2Cert :=
  .mod8Obstruction 41625 3325094157
    { n := 41625, factors := [(3, 2), (5, 3), (37, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 37] }
    7 (.smallPrime 7)

theorem certPrefix41625_valid : checkQuadFormNeg2Cert certPrefix41625 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 37^2 ‖ n` (`m₀ = 41625`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_41625 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 41625 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 41625 (n / 41625 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix41625_valid n h_qpn h_dvd h_cop

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 43^2` (`m₀ = 48375`, `631 ∣ D`). -/
def certPrefix48375 : QuadFormNeg2Cert :=
  .mod8Obstruction 48375 4473634143
    { n := 48375, factors := [(3, 2), (5, 3), (43, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 43] }
    631 (.smallPrime 631)

theorem certPrefix48375_valid : checkQuadFormNeg2Cert certPrefix48375 = true := by
  decide

/-- No quasiperfect number has exact prefix `3^4 * 5^6 * 43^2 ‖ n` (`m₀ = 48375`). -/
@[ualbf_core_theorem]
theorem no_qpn_exact_prefix_48375 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 48375 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 48375 (n / 48375 ^ 2)) : False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix48375_valid n h_qpn h_dvd h_cop

/-! ### Part 4: Exact-Valuation Prefix Bridge Helpers -/

/-- Combine two coprime exact prime-power divisibilities into a single exact prefix square. -/
lemma exact_prefix_sq_mul {n a b : ℕ}
    (ha_dvd : a ^ 2 ∣ n) (ha_cop : Nat.Coprime a (n / a ^ 2))
    (hb_dvd : b ^ 2 ∣ n) (hb_cop : Nat.Coprime b (n / b ^ 2))
    (hab : Nat.Coprime a b) :
    (a * b) ^ 2 ∣ n ∧ Nat.Coprime (a * b) (n / (a * b) ^ 2) := by
  have hab_sq : Nat.Coprime (a ^ 2) (b ^ 2) := (hab.pow_left 2).pow_right 2
  have hdvd : (a * b) ^ 2 ∣ n := by
    rw [mul_pow]
    exact hab_sq.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
  have hcop_a : Nat.Coprime a (n / (a * b) ^ 2) := by
    have hdiv_dvd : n / (a * b) ^ 2 ∣ n / a ^ 2 := by
      rcases hdvd with ⟨k, hk⟩
      by_cases ha0 : a = 0
      · subst ha0; simp [hk]
      by_cases hb0 : b = 0
      · subst hb0; simp [hk]
      have ha2 : 0 < a ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero ha0)
      have hab2 : 0 < (a * b) ^ 2 := Nat.pow_pos (Nat.mul_pos (Nat.pos_of_ne_zero ha0)
        (Nat.pos_of_ne_zero hb0))
      rw [hk, Nat.mul_div_cancel_left _ hab2]
      refine ⟨b ^ 2, ?_⟩
      have hrewrite : (a * b) ^ 2 * k = a ^ 2 * (b ^ 2 * k) := by ring
      rw [hrewrite, Nat.mul_div_cancel_left _ ha2]
      ring
    exact ha_cop.coprime_dvd_right hdiv_dvd
  have hcop_b : Nat.Coprime b (n / (a * b) ^ 2) := by
    have hdiv_dvd : n / (a * b) ^ 2 ∣ n / b ^ 2 := by
      rcases hdvd with ⟨k, hk⟩
      by_cases ha0 : a = 0
      · subst ha0; simp [hk]
      by_cases hb0 : b = 0
      · subst hb0; simp [hk]
      have hb2 : 0 < b ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hb0)
      have hab2 : 0 < (a * b) ^ 2 := Nat.pow_pos (Nat.mul_pos (Nat.pos_of_ne_zero ha0)
        (Nat.pos_of_ne_zero hb0))
      rw [hk, Nat.mul_div_cancel_left _ hab2]
      refine ⟨a ^ 2, ?_⟩
      have hrewrite : (a * b) ^ 2 * k = b ^ 2 * (a ^ 2 * k) := by ring
      rw [hrewrite, Nat.mul_div_cancel_left _ hb2]
      ring
    exact hb_cop.coprime_dvd_right hdiv_dvd
  exact ⟨hdvd, hcop_a.mul_left hcop_b⟩

/-- Convert `ExactValuation p (2 * k) n` (for prime `p`) to `(p ^ k) ^ 2 ∣ n` and
    `Nat.Coprime (p ^ k) (n / (p ^ k) ^ 2)`. -/
lemma exact_prefix_sq_of_exactValuation {n p k : ℕ} (hp : p.Prime)
    (h : ExactValuation p (2 * k) n) :
    (p ^ k) ^ 2 ∣ n ∧ Nat.Coprime (p ^ k) (n / (p ^ k) ^ 2) := by
  have hpow : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [hpow]
  refine ⟨h.1, ?_⟩
  have hp_not_dvd : ¬ (p ∣ n / p ^ (2 * k)) := by
    intro hpdvd
    rcases hpdvd with ⟨m, hm⟩
    have hn : n = p ^ (2 * k) * (n / p ^ (2 * k)) := (Nat.mul_div_cancel' h.1).symm
    have hnext : p ^ (2 * k + 1) ∣ n := by
      rw [hn, hm, pow_succ]
      exact ⟨m, by ring⟩
    exact h.2 hnext
  exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hp_not_dvd).pow_left k

/-- Bridge from `ExactValuation 3 4 n ∧ ExactValuation 5 6 n` to `1125^2 ‖ n`. -/
lemma exact_prefix_1125_of_exactVal {n : ℕ}
    (h3 : ExactValuation 3 4 n) (h5 : ExactValuation 5 6 n) :
    1125 ^ 2 ∣ n ∧ Nat.Coprime 1125 (n / 1125 ^ 2) := by
  have h3' := exact_prefix_sq_of_exactValuation (k := 2) (by decide : Nat.Prime 3) h3
  have h5' := exact_prefix_sq_of_exactValuation (k := 3) (by decide : Nat.Prime 5) h5
  simpa only [show 3 ^ 2 * 5 ^ 3 = 1125 by decide] using
    exact_prefix_sq_mul h3'.1 h3'.2 h5'.1 h5'.2 (by decide)

/-- Bridge from `ExactValuation 3 4 n`, `ExactValuation 5 6 n`, and `ExactValuation q 2 n`
    (for prime `q` coprime to `1125`) to `(1125 * q)^2 ‖ n`. -/
lemma exact_prefix_1125_mul_of_exactVal {n q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime 1125 q)
    (h3 : ExactValuation 3 4 n) (h5 : ExactValuation 5 6 n) (hq2 : ExactValuation q 2 n) :
    (1125 * q) ^ 2 ∣ n ∧ Nat.Coprime (1125 * q) (n / (1125 * q) ^ 2) := by
  have h1125 := exact_prefix_1125_of_exactVal h3 h5
  have hq' := exact_prefix_sq_of_exactValuation (k := 1) hq hq2
  rw [pow_one] at hq'
  exact exact_prefix_sq_mul h1125.1 h1125.2 hq'.1 hq'.2 hcop

end UALBF.Certificate.QuadFormNeg2BottleneckCerts
