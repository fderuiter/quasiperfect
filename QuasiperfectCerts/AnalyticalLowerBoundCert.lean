import Quasiperfect.AnalyticalLowerBound
import QuasiperfectCerts.Coprime1155Omega42Cert
import QuasiperfectCerts.Coprime3Omega10Cert
import QuasiperfectCerts.Div3Omega8Cert
import QuasiperfectCerts.EllipticTailCert
import QuasiperfectCerts.LargestPrimeFactorCert
import QuasiperfectCerts.MultiplicityBoundsCert
import QuasiperfectCerts.PrasadSunithaCert
import QuasiperfectCerts.ValuationOrderCert
/-!
# Certified Analytical Lower Bounds on Quasiperfect Numbers

Instantiates the parameterized branch theorems in
`Quasiperfect/AnalyticalLowerBound.lean` with `Div3Omega8Cert`,
`MultiplicityBoundsCert` (`τ(N) ≥ 25,515`, `Ω(N) ≥ 24`), `Coprime3Omega10Cert`
(`ω(N) ≥ 10`), `Coprime1155Omega42Cert` (`ω(N) ≥ 42`), `LargestPrimeFactorCert`
(`(71, 103)`, `103`), `PrasadSunithaCert` (`omegaBoundsHyp`), and `ValuationOrderCert`
(`improvedPrimeFloorTable_valid`), deriving the unconditional analytical lower bounds
`qpn_lower_bound_div_3_5_17`, `qpn_lower_bound_div_3_5_17_cert`,
`qpn_lower_bound_div_15`, `qpn_lower_bound_div_3`, `qpn_lower_bound_div_5_coprime_3`,
`qpn_lower_bound_coprime_15`, `qpn_lower_bound_coprime_3`,
`qpn_lower_bound_coprime_21`, `qpn_lower_bound_coprime_105`,
`qpn_lower_bound_coprime_1155`, `qpn_lower_bound_coprime_15015`,
`qpn_lower_bound_unconditional`, and the mod-9 / mod-27
branch bounds.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.AnalyticalLowerBound

open UALBF
open UALBF.QPN.Div3Omega8.Div3Omega8Cert
open UALBF.QPN.MultiplicityBounds
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ValuationOrderCert

/-- Abundancy-coupled analytical lower bound for `3 ∣ N`, `5 ∣ N`, `17 ∣ N`:
    `N ≥ 6407037016764874446602445636196628` (`> 6.4070 × 10^33`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_3_5_17 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : 17 ∣ N)
    (h_tau : 25515 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k)) :
    6407037016764874446602445636196628 ≤ N :=
  qpn_lower_bound_div_3_5_17_of_cert omegaBoundsHyp improvedPrimeFloorTable_valid
    h_qpn h3 h5 h17 h_tau h_bigOmega

/-- Abundancy-coupled analytical lower bound for `3 ∣ N`, `5 ∣ N`, `17 ∣ N`:
    `N ≥ 6407037016764874446602445636196628` (`> 6.4070 × 10^33`), wiring
    `qpn_tau_ge_25515_div_15` and `qpn_bigOmega_ge_24_div_15`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_div_3_5_17_cert {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : 17 ∣ N) :
    6407037016764874446602445636196628 ≤ N := by
  have h15 : 15 ∣ N := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
  exact qpn_lower_bound_div_3_5_17 h_qpn h3 h5 h17
    (qpn_tau_ge_25515_div_15 h_qpn h15)
    (qpn_bigOmega_ge_24_div_15 h_qpn h15)

/-- Abundancy-coupled analytical lower bound for `15 ∣ N`:
    `N ≥ 2875229984422060080513468613367977` (`> 2.8752 × 10^33`), wiring
    `qpn_tau_ge_25515_div_15` and `qpn_bigOmega_ge_24_div_15`. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    2875229984422060080513468613367977 ≤ N := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h_tau := qpn_tau_ge_25515_div_15 h_qpn h15
  have h_bigOmega := qpn_bigOmega_ge_24_div_15 h_qpn h15
  by_cases h17 : 17 ∣ N
  · exact le_trans (by decide) (qpn_lower_bound_div_3_5_17 h_qpn h3 h5 h17 h_tau h_bigOmega)
  · by_cases h23 : 23 ∣ N
    · exact qpn_lower_bound_div_3_5_23 omegaBoundsHyp improvedPrimeFloorTable_valid
        h_qpn h3 h5 h23 h_tau h_bigOmega
    · exact qpn_lower_bound_div_3_5_not_17_23 omegaBoundsHyp improvedPrimeFloorTable_valid
        h_qpn h3 h5 h17 h23 h_tau h_bigOmega

/-- Abundancy-coupled analytical lower bound for `3 ∣ N ∧ ¬(5 ∣ N)`:
    `N ≥ 1002761148768862109645658188039841` (`> 1.0027 × 10^33`), wiring
    `qpn_div_3_not_div_5_omega_ge_8`, `qpn_tau_ge_30375_div_3_not_div_5`,
    `qpn_bigOmega_ge_24_div_3_not_div_5`, and `exists_prime_dvd_ge_103`. -/
theorem qpn_lower_bound_div_3_not_div_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) :
    1002761148768862109645658188039841 ≤ N :=
  qpn_lower_bound_div_3_not_div_5_of_omega improvedPrimeFloorTable_valid h_qpn h3 h5
    (qpn_div_3_not_div_5_omega_ge_8 h_qpn h3 h5)
    (qpn_tau_ge_30375_div_3_not_div_5 h_qpn h3 h5)
    (qpn_bigOmega_ge_24_div_3_not_div_5 h_qpn h3 h5)
    (UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_ge_103 h_qpn)

/-- Abundancy-coupled analytical lower bound for any 3-divisible quasiperfect number `N`:
    `N ≥ 1002761148768862109645658188039841` (`> 1.0027 × 10^33`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    1002761148768862109645658188039841 ≤ N := by
  by_cases h5 : 5 ∣ N
  · have h15 : 15 ∣ N := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
    exact le_trans (by decide) (qpn_lower_bound_div_15 h_qpn h15)
  · exact qpn_lower_bound_div_3_not_div_5 h_qpn h3 h5

/-- Abundancy-coupled analytical lower bound for any quasiperfect number with
    `gcd(N, 15) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop15 : N.gcd 15 = 1) :
    94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 ≤ N :=
  qpn_lower_bound_coprime_15_of_cert improvedPrimeFloorTable_valid h_qpn h_cop15

/-- Abundancy-coupled analytical lower bound for `gcd(N, 15) = 1` with `N % 9 ∈ {1, 7}`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_coprime_15_mod_nine_one_or_seven {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 ≤ N :=
  qpn_lower_bound_coprime_15_mod_nine_one_or_seven_of_cert improvedPrimeFloorTable_valid
    h_qpn h_cop15 hmod

/-- Abundancy-coupled analytical lower bound for `gcd(N, 15) = 1` with `N % 27 ∈ {4, 22}`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_coprime_15_mod_27_four_or_twentytwo {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (hmod : N % 27 = 4 ∨ N % 27 = 22) :
    4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 ≤ N :=
  qpn_lower_bound_coprime_15_mod_27_four_or_twentytwo_of_cert improvedPrimeFloorTable_valid
    h_qpn h_cop15 hmod

/-- Abundancy-coupled analytical lower bound for `gcd(N, 3) = 1`, `5 ∣ N`, `N % 9 ∈ {1, 7}`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_div_5_coprime_3_mod_nine_one_or_seven {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N)
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    14156757337613863735623862681356158344643776 ≤ N :=
  qpn_lower_bound_div_5_coprime_3_mod_nine_one_or_seven_of_cert omegaBoundsHyp
    improvedPrimeFloorTable_valid h_qpn h_cop3 h5 hmod

/-- Abundancy-coupled analytical lower bound for any quasiperfect number with
    `gcd(N, 3) = 1` and `5 ∣ N`:
    `N ≥ 52793773194670210165164823551526804746745958` (`> 5.2793 × 10^43`), wiring
    `qpn_coprime_3_omega_ge_10` and `exists_two_primes_dvd_ge_71_103`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    52793773194670210165164823551526804746745958 ≤ N :=
  qpn_lower_bound_div_5_coprime_3_of_two_primes improvedPrimeFloorTable_valid h_qpn h_cop3 h5
    (UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10 h_qpn h_cop3)
    (UALBF.QPN.LargestPrimeFactor.exists_two_primes_dvd_ge_71_103 h_qpn)

/-- Abundancy-coupled analytical lower bound for any quasiperfect number coprime to 3:
    `N ≥ 52793773194670210165164823551526804746745958` (`> 5.2793 × 10^43`,
    minimum of the `5 ∣ N` and `gcd(N, 15) = 1` branches). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) :
    52793773194670210165164823551526804746745958 ≤ N := by
  by_cases h5 : 5 ∣ N
  · exact qpn_lower_bound_div_5_coprime_3 h_qpn h_cop3 h5
  · have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop3' : N.Coprime 3 := h_cop3
    have h_cop15 : N.gcd 15 = 1 := (h_cop3'.mul_right h_cop5).gcd_eq_one
    have h15 := qpn_lower_bound_coprime_15 h_qpn h_cop15
    omega

/-- Abundancy-coupled analytical lower bound for any quasiperfect number with
    `gcd(N, 21) = 1`: `N ≥ 1.2446 × 10^86`, coupling `exists_prime_dvd_ge_103`
    with `improvedPrimeFloorTable_valid`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop21 : N.gcd 21 = 1) :
    124465781174622084862514595777846889378523233501260671873267186502301769457712511874987 ≤ N :=
  qpn_lower_bound_coprime_21_of_cert improvedPrimeFloorTable_valid h_qpn h_cop21
    (UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_ge_103 h_qpn)

/-- Abundancy-coupled analytical lower bound for any quasiperfect number with
    `gcd(N, 105) = 1`: `N ≥ 3.7173 × 10^286`, using `improvedPrimeFloorTable_valid`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop105 : N.gcd 105 = 1) :
    37173498983221853745007475057532061222152593483194482166650021671531460361742798637298184682955070211629164122086361706232934427771724697909794002197897028023127919570045896330795590612761995619586070734828675520854355396331925113813987978804380865720038464891908038719483902919589116636 ≤ N :=
  qpn_lower_bound_coprime_105_of_cert improvedPrimeFloorTable_valid h_qpn h_cop105

/-- Abundancy-coupled analytical lower bound for any quasiperfect number with
    `gcd(N, 1155) = 1`: `N ≥ 2.6207 × 10^468`, composing `qpn_coprime_1155_omega_ge_42`
    with `improvedPrimeFloorTable_valid`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_coprime_1155 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop1155 : N.gcd 1155 = 1) :
    2620752467396403820986199599885612070647495871070023219627841852072620427874924058728250617546284256671457758439690684672865351656142202626528129975990191089397437472714629475835405549579681994460939111450394439076735823172578350625024227612216888577131308592367618093069471399059732873713180998136099785458380702536190789130922499905979949404343697815712754009030277342537030209242546445350069578436186049631016087978684261650522376979704236334012591001328931771671438 ≤ N :=
  qpn_lower_bound_coprime_1155_of_cert improvedPrimeFloorTable_valid h_qpn h_cop1155
    (UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42 h_qpn h_cop1155)

/-- Abundancy-coupled analytical lower bound for any quasiperfect number with
    `gcd(N, 15015) = 1`: `N ≥ 2.2538 × 10^878`, using `improvedPrimeFloorTable_valid`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_coprime_15015 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop15015 : N.gcd 15015 = 1) :
    225384700300630864526378259884407516807658000415928471240117271155611154519030324098541590189327441604574105191177266655031883814279104909490704680188221206642491103631566854908806473488082199882327021474054593169797360812834175652500605746661133513860719914730384664509211889382453349465570221195152970795235434060330169569241323329993010015003707726353331897257937038006289474899298789897537221155625702621697123227566769827505963118349353567898508083427687244893779496688263161024800123883515259657195666117153700101462362925874329341692623071084857624849737190408870221692262519656331949403457290019620980425579956256284461433575277266625659793486839310561769661877847261916261772351385247044631259135391280609598088647208457717702922050766652461101733629676573328544985054139722809245660572766759025508087706670544672963825697658613292799856712276912440391550110691035791958 ≤ N :=
  qpn_lower_bound_coprime_15015_of_cert improvedPrimeFloorTable_valid h_qpn h_cop15015

/-- Unconditional abundancy-coupled analytical lower bound for every quasiperfect number `N`:
    `N ≥ 1002761148768862109645658188039841` (`> 1.0027 × 10^33`), combining all 70 certified
    valuation floors, the `p ≡ 1 (mod 24)` (`v_p ≥ 8`) and `p ≡ 1 (mod 15)` (`v_p ≥ 6`)
    exponent floors, dual upper-Euler Lagrangian minimization, `v_3` (`val_3_mod_12`) and
    `v_5` (`val_5_mod_10`) splitting, Subcase 1b prime splitting (including 41-split),
    certified multiplicity bounds (`τ(N) ≥ 25,515`, `Ω(N) ≥ 24`), `ω(N) ≥ 10` for `3 ∤ N`,
    LPF coupling (`exists_prime_dvd_ge_103` and `exists_two_primes_dvd_ge_71_103`), and
    Euler-product abundancy (`E(N) > 2`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_unconditional {N : ℕ} (h_qpn : IsQuasiperfect N) :
    1002761148768862109645658188039841 ≤ N := by
  by_cases h3 : 3 ∣ N
  · exact qpn_lower_bound_div_3 h_qpn h3
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
    have hc3 := qpn_lower_bound_coprime_3 h_qpn h_cop3
    omega

/-! ### Certified Exact-Prefix `ω(N)` Lower Bounds from Full One- & Two-Prime Tail Closures -/

private lemma card_two_primes_le_primeFactors (p q : ℕ) {m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpd : p ∣ m) (hqd : q ∣ m) (hm : m ≠ 0) :
    2 ≤ m.primeFactors.card := by
  have hsub : ({p, q} : Finset ℕ) ⊆ m.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqd, hm⟩
  have hcard : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hne
  linarith [Finset.card_le_card hsub]

private lemma card_three_primes_le_primeFactors (p q r : ℕ) {m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpd : p ∣ m) (hqd : q ∣ m) (hrd : r ∣ m) (hm : m ≠ 0) :
    3 ≤ m.primeFactors.card := by
  have hsub : ({p, q, r} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqd, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, hrd, hm⟩
  have hcard : ({p, q, r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
  linarith [Finset.card_le_card hsub]

/-- Certified exact-prefix `ω(N) ≥ 5` bound for `3^4 * 7^4 ‖ N` (`m₀ = 441`),
    instantiating `qpn_omega_ge_of_exact_prefix_one_two_prime_closed` with
    `qpn_one_prime_tail_closed_441` and `qpn_two_prime_tail_closed_441`. -/
@[ualbf_core_theorem]
theorem qpn_exact_441_omega_ge_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 441 ^ 2 ∣ N) (h_cop : Nat.Coprime 441 (N / 441 ^ 2)) :
    3 ≤ (N / 441 ^ 2).primeFactors.card ∧ 5 ≤ N.primeFactors.card := by
  have h := qpn_omega_ge_of_exact_prefix_one_two_prime_closed h_qpn (by decide) h_dvd h_cop
    (fun hsig => by have hlb := qpn_lower_bound_unconditional ⟨by decide, hsig⟩; omega)
    UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_441
    (fun p q a b hp hq hlt =>
      UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_closed_441 p a q b hp hq (Nat.ne_of_lt hlt))
  have hm : 2 ≤ (441 : ℕ).primeFactors.card :=
    card_two_primes_le_primeFactors 3 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨h.1, by omega⟩

/-- Certified exact-prefix `ω(N) ≥ 6` bound for `3^4 * 7^4 * 17^2 ‖ N` (`m₀ = 7497`),
    instantiating `qpn_omega_ge_of_exact_prefix_one_two_prime_closed` with
    `qpn_one_prime_tail_closed_7497` and `qpn_two_prime_tail_closed_7497`. -/
@[ualbf_core_theorem]
theorem qpn_exact_7497_omega_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 7497 ^ 2 ∣ N) (h_cop : Nat.Coprime 7497 (N / 7497 ^ 2)) :
    3 ≤ (N / 7497 ^ 2).primeFactors.card ∧ 6 ≤ N.primeFactors.card := by
  have h := qpn_omega_ge_of_exact_prefix_one_two_prime_closed h_qpn (by decide) h_dvd h_cop
    (fun hsig => by have hlb := qpn_lower_bound_unconditional ⟨by decide, hsig⟩; omega)
    UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_7497
    (fun p q a b hp hq hlt =>
      UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_closed_7497 p a q b hp hq (Nat.ne_of_lt hlt))
  have hm : 3 ≤ (7497 : ℕ).primeFactors.card :=
    card_three_primes_le_primeFactors 3 7 17 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, by omega⟩

/-- Certified exact-prefix `ω(N) ≥ 5` bound for `3^4 * 5^6 ‖ N` (`m₀ = 1125`),
    instantiating `qpn_omega_ge_of_exact_prefix_one_two_prime_closed` with
    `qpn_one_prime_tail_closed_1125` and `qpn_two_prime_tail_closed_1125`. -/
@[ualbf_core_theorem]
theorem qpn_exact_1125_omega_ge_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 1125 ^ 2 ∣ N) (h_cop : Nat.Coprime 1125 (N / 1125 ^ 2)) :
    3 ≤ (N / 1125 ^ 2).primeFactors.card ∧ 5 ≤ N.primeFactors.card := by
  have h := qpn_omega_ge_of_exact_prefix_one_two_prime_closed h_qpn (by decide) h_dvd h_cop
    (fun hsig => by have hlb := qpn_lower_bound_unconditional ⟨by decide, hsig⟩; omega)
    UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_1125
    (fun p q a b hp hq hlt =>
      UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_closed_1125 p a q b hp hq (Nat.ne_of_lt hlt))
  have hm : 2 ≤ (1125 : ℕ).primeFactors.card :=
    card_two_primes_le_primeFactors 3 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨h.1, by omega⟩

/-- Certified exact-prefix `ω(N) ≥ 6` bound for `3^4 * 5^6 * 17^2 ‖ N` (`m₀ = 19125`),
    instantiating `qpn_omega_ge_of_exact_prefix_one_two_prime_closed` with
    `qpn_one_prime_tail_closed_19125` and `qpn_two_prime_tail_closed_19125`. -/
@[ualbf_core_theorem]
theorem qpn_exact_19125_omega_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 19125 ^ 2 ∣ N) (h_cop : Nat.Coprime 19125 (N / 19125 ^ 2)) :
    3 ≤ (N / 19125 ^ 2).primeFactors.card ∧ 6 ≤ N.primeFactors.card := by
  have h := qpn_omega_ge_of_exact_prefix_one_two_prime_closed h_qpn (by decide) h_dvd h_cop
    (fun hsig => by have hlb := qpn_lower_bound_unconditional ⟨by decide, hsig⟩; omega)
    UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_19125
    (fun p q a b hp hq hlt =>
      UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_closed_19125 p a q b hp hq (Nat.ne_of_lt hlt))
  have hm : 3 ≤ (19125 : ℕ).primeFactors.card :=
    card_three_primes_le_primeFactors 3 5 17 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, by omega⟩

/-- Certified exact-prefix `ω(N) ≥ 6` bound for `3^4 * 5^6 * 41^2 ‖ N` (`m₀ = 46125`),
    instantiating `qpn_omega_ge_of_exact_prefix_one_two_prime_closed` with
    `qpn_one_prime_tail_closed_46125` and `qpn_two_prime_tail_closed_46125`. -/
@[ualbf_core_theorem]
theorem qpn_exact_46125_omega_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 46125 ^ 2 ∣ N) (h_cop : Nat.Coprime 46125 (N / 46125 ^ 2)) :
    3 ≤ (N / 46125 ^ 2).primeFactors.card ∧ 6 ≤ N.primeFactors.card := by
  have h := qpn_omega_ge_of_exact_prefix_one_two_prime_closed h_qpn (by decide) h_dvd h_cop
    (fun hsig => by have hlb := qpn_lower_bound_unconditional ⟨by decide, hsig⟩; omega)
    UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_46125
    (fun p q a b hp hq hlt =>
      UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_closed_46125 p a q b hp hq (Nat.ne_of_lt hlt))
  have hm : 3 ≤ (46125 : ℕ).primeFactors.card :=
    card_three_primes_le_primeFactors 3 5 41 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, by omega⟩

/-- Certified exact-prefix `ω(N) ≥ 5` bound for `3^12 * 5^6 ‖ N` (`m₀ = 91125`),
    instantiating `qpn_omega_ge_of_exact_prefix_one_two_prime_closed` with
    `qpn_one_prime_tail_closed_91125` and `qpn_two_prime_tail_closed_91125`. -/
@[ualbf_core_theorem]
theorem qpn_exact_91125_omega_ge_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 91125 ^ 2 ∣ N) (h_cop : Nat.Coprime 91125 (N / 91125 ^ 2)) :
    3 ≤ (N / 91125 ^ 2).primeFactors.card ∧ 5 ≤ N.primeFactors.card := by
  have h := qpn_omega_ge_of_exact_prefix_one_two_prime_closed h_qpn (by decide) h_dvd h_cop
    (fun hsig => by have hlb := qpn_lower_bound_unconditional ⟨by decide, hsig⟩; omega)
    UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_91125
    (fun p q a b hp hq hlt =>
      UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_closed_91125 p a q b hp hq (Nat.ne_of_lt hlt))
  have hm : 2 ≤ (91125 : ℕ).primeFactors.card :=
    card_two_primes_le_primeFactors 3 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨h.1, by omega⟩

end UALBF.QPN.AnalyticalLowerBound
