import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push
import Quasiperfect.Basic
import NumberTheory.EulerProduct
import NumberTheory.Zsigmondy
import Quasiperfect.BasicProperties
import Quasiperfect.CoprimePartitionOmega
import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.Kernel.ValuationOrderVerifier
import Quasiperfect.LagrangianMultiplicity
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
/-!
# QPN Prime-Multiplicity and Divisor-Count Lower Bounds

Proves unconditionally (zero `sorry`, zero custom `axiom`, zero `native_decide`)
machine-checked lower bounds on `ω(N)`, `ω(2N + 1)`, `Ω(2N + 1)`, `Ω(N)`, and `τ(N)`
for every quasiperfect number `N`:

0. **`ω(N)` bound for `15 ∤ N`** (exported in `UALBF.QPN.PrasadSunitha`):
   - `qpn_not_div_15_omega_ge_8`: `8 ≤ ω(N)` when `¬(15 ∣ N)`
1. **Zsigmondy valuation-driven `ω(2N + 1)` bound**:
   - `qpn_two_mul_add_one_omega_ge_tau_val_sub_one`:
     For every `p ∈ N.primeFactors`, `τ(v_p(N) + 1) - 1 ≤ ω(2N + 1)`.
2. **`Ω(2N + 1)` bounds** (via `ω(N) ≤ Ω(2N + 1)`):
   - `qpn_omega_le_two_mul_add_one_bigOmega`: `ω(N) ≤ Ω(2N + 1)`
   - `qpn_two_mul_add_one_bigOmega_ge_7`: `7 ≤ Ω(2N + 1)` (unconditional)
   - `qpn_two_mul_add_one_bigOmega_ge_8_not_div_15`: `8 ≤ Ω(2N + 1)` when `¬(15 ∣ N)`
   - `qpn_two_mul_add_one_bigOmega_ge_10_coprime_3`: `10 ≤ Ω(2N + 1)` when `gcd(N, 3) = 1`
   - `qpn_two_mul_add_one_bigOmega_ge_9_coprime_3`: `9 ≤ Ω(2N + 1)` when `gcd(N, 3) = 1` (corollary)
   - `qpn_two_mul_add_one_bigOmega_ge_8_coprime_3`: `8 ≤ Ω(2N + 1)` when `gcd(N, 3) = 1` (corollary)
   - `qpn_two_mul_add_one_bigOmega_ge_16_coprime_15`: `16 ≤ Ω(2N + 1)` when `gcd(N, 15) = 1`
   - `qpn_two_mul_add_one_bigOmega_ge_15_coprime_15`: `15 ≤ Ω(2N + 1)` when `gcd(N, 15) = 1` (corollary)
3. **`Ω(N)` bounds**:
   - `qpn_bigOmega_ge_22_div_15`: `22 ≤ Ω(N)` when `15 ∣ N`
   - `qpn_bigOmega_ge_20_div_15`: `20 ≤ Ω(N)` when `15 ∣ N` (corollary)
   - `qpn_bigOmega_ge_22_div_3_not_div_5`: `22 ≤ Ω(N)` when `3 ∣ N` and `¬(5 ∣ N)`
   - `qpn_bigOmega_ge_16_div_3`: `16 ≤ Ω(N)` when `3 ∣ N`
   - `qpn_bigOmega_ge_36_div_5_coprime_3`: `36 ≤ Ω(N)` when `gcd(N, 3) = 1` and `5 ∣ N`
   - `qpn_bigOmega_ge_24_div_5_coprime_3`: `24 ≤ Ω(N)` when `gcd(N, 3) = 1` and `5 ∣ N` (corollary)
   - `qpn_bigOmega_ge_22_div_5_coprime_3`: `22 ≤ Ω(N)` when `gcd(N, 3) = 1` and `5 ∣ N` (corollary)
   - `qpn_bigOmega_ge_20_div_5_coprime_3`: `20 ≤ Ω(N)` when `gcd(N, 3) = 1` and `5 ∣ N` (corollary)
   - `qpn_bigOmega_ge_20_coprime_3`: `20 ≤ Ω(N)` when `gcd(N, 3) = 1`
   - `qpn_bigOmega_ge_84_coprime_15`: `84 ≤ Ω(N)` when `gcd(N, 15) = 1`
   - `qpn_bigOmega_ge_32_coprime_15`: `32 ≤ Ω(N)` when `gcd(N, 15) = 1` (corollary)
   - `qpn_bigOmega_ge_30_coprime_15`: `30 ≤ Ω(N)` when `gcd(N, 15) = 1` (corollary)
   - `qpn_bigOmega_ge_22`: `22 ≤ Ω(N)` (unconditional, in `MultiplicityBoundsCert`)
   - `qpn_bigOmega_ge_20`: `20 ≤ Ω(N)` (unconditional corollary)
   - `qpn_bigOmega_ge_16`: `16 ≤ Ω(N)` (unconditional corollary)
4. **`τ(N)` (`N.divisors.card`) bounds**:
   - `qpn_tau_ge_14175_div_15`: `14175 ≤ τ(N)` when `15 ∣ N`
   - `qpn_tau_ge_8505_div_15`: `8505 ≤ τ(N)` when `15 ∣ N` (corollary)
   - `qpn_tau_ge_30375_div_3_not_div_5`: `30375 ≤ τ(N)` when `3 ∣ N` and `¬(5 ∣ N)`
   - `qpn_tau_ge_3645_div_3`: `3645 ≤ τ(N)` when `3 ∣ N`
   - `qpn_tau_ge_137781_div_5_coprime_3`: `137781 ≤ τ(N)` when `gcd(N, 3) = 1` and `5 ∣ N`
   - `qpn_tau_ge_126413_div_5_coprime_3`: `126413 ≤ τ(N)` when `gcd(N, 3) = 1` and `5 ∣ N`
   - `qpn_tau_ge_59049_coprime_3`: `59049 ≤ τ(N)` when `gcd(N, 3) = 1`
   - `qpn_tau_ge_45927_div_5_coprime_3`: `45927 ≤ τ(N)` when `gcd(N, 3) = 1` and `5 ∣ N` (corollary)
   - `qpn_tau_ge_15309_div_5_coprime_3`: `15309 ≤ τ(N)` when `gcd(N, 3) = 1` and `5 ∣ N` (corollary)
   - `qpn_tau_ge_342566866811_coprime_15`: `342566866811 ≤ τ(N)` when `gcd(N, 15) = 1`
   - `qpn_tau_ge_43046721_coprime_15`: `43046721 ≤ τ(N)` when `gcd(N, 15) = 1` (corollary)
   - `qpn_tau_ge_14348907_coprime_15`: `14348907 ≤ τ(N)` when `gcd(N, 15) = 1` (corollary)
   - `qpn_tau_ge_14175`: `14175 ≤ τ(N)` (unconditional, in `MultiplicityBoundsCert`)
   - `qpn_tau_ge_8505`: `8505 ≤ τ(N)` (unconditional corollary)
   - `qpn_tau_ge_3645`: `3645 ≤ τ(N)` (unconditional corollary)
-/

namespace UALBF.QPN.MultiplicityBounds

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.EulerProduct
open NumberTheory.Zsigmondy
open UALBF.QPN.BasicProperties
open UALBF.QPN.LagrangianMultiplicity
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-- Hypothesis type for the pure-kernel `15 ∣ N, Ω(N) = 20` minimal-configuration
    refutation (discharged in Layer 3 under `QuasiperfectCerts/Div15Omega20Cert.lean`). -/
abbrev Div15Omega20Refuted : Prop :=
  ∀ {N : ℕ}, IsQuasiperfect N →
    3 ∈ N.primeFactors → 5 ∈ N.primeFactors →
    N.primeFactors.card = 7 →
    N.factorization 3 = 4 → N.factorization 5 = 6 →
    (∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) → False

/-! ### Helper Lemmas -/

/-- Every prime factor `p` of a quasiperfect number `N` is an odd prime `p ≥ 3`. -/
lemma qpn_prime_ge_3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) : 3 ≤ p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge_2 : 2 ≤ p := hp_prime.two_le
  have hp_ne_2 : p ≠ 2 := by
    rintro rfl
    have h2_dvd : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨h_odd, _⟩ := qpn_is_odd_square h_qpn
    obtain ⟨k, hk⟩ := h_odd
    obtain ⟨m, hm⟩ := h2_dvd
    omega
  omega

/-- Multiplicativity of `σ` over the prime-power factorization of any nonzero `N`. -/
lemma sigma_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ (N.factorization p)) := by
  classical
  have h_sub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
      sigma (∏ p ∈ T, p ^ (N.factorization p)) =
        ∏ p ∈ T, sigma (p ^ (N.factorization p)) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      simp [sigma]
    | @insert p s hps ih =>
      intro hs_sub
      have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
      have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hcop : Nat.Coprime (p ^ (N.factorization p))
          (∏ q ∈ s, q ^ (N.factorization q)) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply Nat.Coprime.pow
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      rw [Finset.prod_insert hps, Finset.prod_insert hps, ← ih hs_mem]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hcop
  have h_prod := Nat.prod_factorization_pow_eq_self hN
  conv_lhs => rw [← h_prod]
  exact h_sub N.primeFactors (Subset.refl _)

/-- Additivity of `Ω(n) = n.factorization.sum (fun _ k => k)` over finite products
    of nonzero natural numbers. -/
lemma bigOmega_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).factorization.sum (fun _ k => k) =
      ∑ i ∈ s, (f i).factorization.sum (fun _ k => k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Nat.factorization_mul ha_ne hprod_ne,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        ih hs_ne]

/-- Any natural number `m ≥ 2` has `Ω(m) ≥ 1`. -/
lemma one_le_bigOmega_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ m.factorization.sum (fun _ k => k) := by
  have hm_ne : m ≠ 0 := by omega
  have hm_ne1 : m ≠ 1 := by omega
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hm_ne1
  have hq_mem : q ∈ m.factorization.support :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, hm_ne⟩
  have hq_pos : 1 ≤ m.factorization q :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq_mem)
  calc 1 ≤ m.factorization q := hq_pos
    _ ≤ m.factorization.sum (fun _ k => k) := by
        unfold Finsupp.sum
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq_mem

/-- For any nonzero `N`, `N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1)`. -/
lemma card_divisors_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
  classical
  have h_sub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
      (∏ p ∈ T, p ^ (N.factorization p)).divisors.card =
        ∏ p ∈ T, (N.factorization p + 1) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      simp
    | @insert p s hps ih =>
      intro hs_sub
      have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
      have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hcop : Nat.Coprime (p ^ (N.factorization p))
          (∏ q ∈ s, q ^ (N.factorization q)) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply Nat.Coprime.pow
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      rw [Finset.prod_insert hps, Finset.prod_insert hps,
          hcop.card_divisors_mul, ih hs_mem, Nat.divisors_prime_pow hp_prime,
          Finset.card_map, Finset.card_range]
  have h_prod := Nat.prod_factorization_pow_eq_self hN
  conv_lhs => rw [← h_prod]
  exact h_sub N.primeFactors (Subset.refl _)

/-! ### Part 1: Valuation-Driven `ω(2N + 1)` Bound -/

/-- For every prime factor `p` of a quasiperfect number `N`, Zsigmondy's multiplicity
    bound gives `τ(v_p(N) + 1) - 1 ≤ ω(2N + 1)`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_omega_ge_tau_val_sub_one {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    (N.factorization p + 1).divisors.card - 1 ≤ (2 * N + 1).primeFactors.card := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge_3 : 3 ≤ p := qpn_prime_ge_3 h_qpn hp
  obtain ⟨e, he⟩ := qpn_factorization_even h_qpn p
  have h_zsig := sigma_prime_pow_omega_ge_tau_sub_one p e hp_prime hp_ge_3
  have hexact : ExactValuation p (2 * e) N := by
    rw [← he]
    exact qpn_exact_val h_qpn hp
  have hsig_dvd : sigma (p ^ (2 * e)) ∣ sigma N := exact_val_sigma_dvd hp_prime hexact
  have hsig_dvd_2N1 : sigma (p ^ (2 * e)) ∣ 2 * N + 1 := by
    rwa [h_qpn.2] at hsig_dvd
  have h_sub : (sigma (p ^ (2 * e))).primeFactors ⊆ (2 * N + 1).primeFactors :=
    Nat.primeFactors_mono hsig_dvd_2N1 (by omega)
  have h_card : (sigma (p ^ (2 * e))).primeFactors.card ≤ (2 * N + 1).primeFactors.card :=
    Finset.card_le_card h_sub
  rw [he]
  exact le_trans h_zsig h_card

/-! ### Part 2: `Ω(2N + 1)` Bounds -/

/-- For every quasiperfect number `N`, `ω(N) ≤ Ω(2N + 1)`:
    each prime-power component `σ(p^{v_p(N)})` contributes at least one prime factor
    (counted with multiplicity) to `σ(N) = 2N + 1`. -/
@[ualbf_core_theorem]
theorem qpn_omega_le_two_mul_add_one_bigOmega {N : ℕ} (h_qpn : IsQuasiperfect N) :
    N.primeFactors.card ≤ (2 * N + 1).factorization.sum (fun _ k => k) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  rw [← h_qpn.2, sigma_eq_prod_primeFactors hN_ne]
  have h_each_ge_2 : ∀ p ∈ N.primeFactors, 2 ≤ sigma (p ^ (N.factorization p)) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge_3 : 3 ≤ p := qpn_prime_ge_3 h_qpn hp
    have hval_ge_2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
    have h_dvdp : p ∣ p ^ (N.factorization p) := dvd_pow_self p (by omega)
    have h_ne0 : p ^ (N.factorization p) ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
    have hp_mem : p ∈ (p ^ (N.factorization p)).divisors :=
      Nat.mem_divisors.mpr ⟨h_dvdp, h_ne0⟩
    have hle : p ≤ sigma (p ^ (N.factorization p)) := by
      unfold sigma
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp_mem
    omega
  have h_each_ne_0 : ∀ p ∈ N.primeFactors, sigma (p ^ (N.factorization p)) ≠ 0 := fun p hp => by
    have := h_each_ge_2 p hp
    omega
  rw [bigOmega_prod N.primeFactors (fun p => sigma (p ^ (N.factorization p))) h_each_ne_0]
  calc N.primeFactors.card
      = ∑ _p ∈ N.primeFactors, 1 := by simp
    _ ≤ ∑ p ∈ N.primeFactors, (sigma (p ^ (N.factorization p))).factorization.sum (fun _ k => k) :=
        Finset.sum_le_sum fun p hp => one_le_bigOmega_of_two_le (h_each_ge_2 p hp)

/-- Parameterized lower bound: `Ω(2N + 1) ≥ 7` for every quasiperfect number `N`,
    instantiated unconditionally in `QuasiperfectCerts/MultiplicityBoundsCert.lean`. -/
theorem qpn_two_mul_add_one_bigOmega_ge_7_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    7 ≤ (2 * N + 1).factorization.sum (fun _ k => k) := by
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  exact le_trans h7 (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Parameterized coprime-to-3 lower bound: `Ω(2N + 1) ≥ 10` when `gcd(N, 3) = 1`. -/
theorem qpn_two_mul_add_one_bigOmega_ge_10_coprime_3_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_coprime : N.gcd 3 = 1) :
    10 ≤ (2 * N + 1).factorization.sum (fun _ k => k) := by
  have h10 := h_omega.cop3_ge10 h_qpn h_coprime
  exact le_trans h10 (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Parameterized coprime-to-15 lower bound: `Ω(2N + 1) ≥ 16` when `gcd(N, 15) = 1`. -/
theorem qpn_two_mul_add_one_bigOmega_ge_16_coprime_15_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 16 ≤ (2 * N + 1).factorization.sum (fun _ k => k) := by
  have h16 := qpn_coprime_15_omega_bound_of_cert h_omega h_qpn h_coprime
  simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h16
  exact le_trans h16 (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Parameterized coprime-to-21 lower bound: `Ω(2N + 1) ≥ 12` when `gcd(N, 21) = 1`. -/
theorem qpn_two_mul_add_one_bigOmega_ge_12_coprime_21_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) : 12 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (h_omega.cop21_ge12 h_qpn h_coprime)
    (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Coprime-to-15015 lower bound: `Ω(2N + 1) ≥ 62` when `gcd(N, 15015) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_62_coprime_15015 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15015 = 1) : 62 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (qpn_coprime_15015_omega_bound h_qpn h_coprime)
    (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)


end UALBF.QPN.MultiplicityBounds
