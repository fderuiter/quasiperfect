import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
import Quasiperfect.Basic
import NumberTheory.EulerProduct
import NumberTheory.Zsigmondy
import Quasiperfect.BasicProperties
import Quasiperfect.Coprime3Omega10Cert
import Quasiperfect.CoprimePartitionOmega
import Quasiperfect.Coprime21Omega12Cert
import Quasiperfect.Coprime105Omega28Cert
import Quasiperfect.Coprime1155Omega42Cert
import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.LagrangianMultiplicity
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
import Quasiperfect.ValuationOrderCert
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
private lemma qpn_prime_ge_3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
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
private lemma sigma_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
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
private lemma bigOmega_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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
private lemma one_le_bigOmega_of_two_le {m : ℕ} (hm : 2 ≤ m) :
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
private lemma card_divisors_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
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

/-- Unconditional lower bound: `Ω(2N + 1) ≥ 7` for every quasiperfect number `N`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_7 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    7 ≤ (2 * N + 1).factorization.sum (fun _ k => k) := by
  have h7 := qpn_hagis1982_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  exact le_trans h7 (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Coprime-to-3 lower bound: `Ω(2N + 1) ≥ 10` when `gcd(N, 3) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_10_coprime_3 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_coprime : N.gcd 3 = 1) :
    10 ≤ (2 * N + 1).factorization.sum (fun _ k => k) := by
  have h10 := qpn_coprime_3_omega_bound h_qpn h_coprime
  simp only [UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at h10
  exact le_trans h10 (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Coprime-to-3 lower bound: `Ω(2N + 1) ≥ 9` when `gcd(N, 3) = 1`
    (corollary of `qpn_two_mul_add_one_bigOmega_ge_10_coprime_3`). -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_9_coprime_3 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_coprime : N.gcd 3 = 1) :
    9 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_two_mul_add_one_bigOmega_ge_10_coprime_3 h_qpn h_coprime)

/-- Coprime-to-3 lower bound: `Ω(2N + 1) ≥ 8` when `gcd(N, 3) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_8_coprime_3 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_coprime : N.gcd 3 = 1) :
    8 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_two_mul_add_one_bigOmega_ge_9_coprime_3 h_qpn h_coprime)

/-- Coprime-to-15 lower bound: `Ω(2N + 1) ≥ 16` when `gcd(N, 15) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_16_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 16 ≤ (2 * N + 1).factorization.sum (fun _ k => k) := by
  have h16 := qpn_coprime_15_omega_bound h_qpn h_coprime
  simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h16
  exact le_trans h16 (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Coprime-to-15 lower bound: `Ω(2N + 1) ≥ 15` when `gcd(N, 15) = 1`
    (corollary of `qpn_two_mul_add_one_bigOmega_ge_16_coprime_15`). -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_15_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 15 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_two_mul_add_one_bigOmega_ge_16_coprime_15 h_qpn h_coprime)

/-- Coprime-to-21 lower bound: `Ω(2N + 1) ≥ 12` when `gcd(N, 21) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_12_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) : 12 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (UALBF.QPN.HagisCohen.qpn_coprime_21_omega_ge_12 h_qpn h_coprime)
    (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Coprime-to-105 lower bound: `Ω(2N + 1) ≥ 28` when `gcd(N, 105) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_28_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) : 28 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (UALBF.QPN.HagisCohen.qpn_coprime_105_omega_ge_28 h_qpn h_coprime)
    (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Coprime-to-105 lower bound: `Ω(2N + 1) ≥ 27` when `gcd(N, 105) = 1`
    (backward-compatible corollary of `qpn_two_mul_add_one_bigOmega_ge_28_coprime_105`). -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_27_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) : 27 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_two_mul_add_one_bigOmega_ge_28_coprime_105 h_qpn h_coprime)

/-- Coprime-to-1155 lower bound: `Ω(2N + 1) ≥ 42` when `gcd(N, 1155) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_42_coprime_1155 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 1155 = 1) : 42 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42 h_qpn h_coprime)
    (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Coprime-to-15015 lower bound: `Ω(2N + 1) ≥ 62` when `gcd(N, 15015) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_62_coprime_15015 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15015 = 1) : 62 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (qpn_coprime_15015_omega_bound h_qpn h_coprime)
    (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-! ### Tier-2 Euler-Product Valuation-Count Lemma (`3 ∣ N ∧ ¬(5 ∣ N)`) -/

/-- The 7 smallest primes `p ≥ 7` with `p % 24 ∈ {17, 23}` and `p ∉ {23, 47}`,
    which are the smallest primes admissible for `v_p(N) = 2` when `3 ∣ N ∧ ¬(5 ∣ N)`. -/
private def tier2AdmissibleSet : Finset ℕ :=
  {17, 41, 71, 89, 113, 137, 167}

private lemma tier2AdmissibleSet_card : tier2AdmissibleSet.card = 7 := by decide

private lemma tier2AdmissibleSet_bounds :
    ∀ q ∈ tier2AdmissibleSet, 2 ≤ q ∧ q ≤ 167 := by decide

private lemma tier2_admissible_small {p : ℕ} (hp_lt : p < 168) (hp_prime : p.Prime)
    (hmod : p % 24 = 17 ∨ p % 24 = 23) (hne23 : p ≠ 23) (hne47 : p ≠ 47) :
    p ∈ tier2AdmissibleSet := by
  have hcases :
      p = 17 ∨ p = 41 ∨ p = 65 ∨ p = 71 ∨ p = 89 ∨ p = 95 ∨
      p = 113 ∨ p = 119 ∨ p = 137 ∨ p = 143 ∨ p = 161 ∨ p = 167 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact absurd hp_prime (by norm_num)
  · decide
  · decide
  · exact absurd hp_prime (by norm_num)
  · decide
  · exact absurd hp_prime (by norm_num)
  · decide
  · exact absurd hp_prime (by norm_num)
  · exact absurd hp_prime (by norm_num)
  · decide

private lemma tier2_euler_prod_le {S : Finset ℕ} (hcard : S.card ≤ 7)
    (hS : ∀ p ∈ S, p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ p ≠ 23 ∧ p ≠ 47) :
    ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
  set T := tier2AdmissibleSet
  set I := S ∩ T
  set S_out := S \ I
  set T_rem := T \ I
  have hI_sub_S : I ⊆ S := Finset.inter_subset_left
  have hI_sub_T : I ⊆ T := Finset.inter_subset_right
  have h_prod_S :
      (∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1))) =
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_sdiff hI_sub_S
  have h_prod_T :
      (∏ p ∈ T_rem, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1))) =
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_sdiff hI_sub_T
  have h_card_le : S_out.card ≤ T_rem.card := by
    have h1 : S_out.card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hI_sub_S
    have h2 : T_rem.card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hI_sub_T
    have hT7 : T.card = 7 := tier2AdmissibleSet_card
    omega
  have h_pivot_ge_1 : (1 : ℚ) ≤ (167 : ℚ) / ((167 : ℚ) - 1) := by norm_num
  have h_S_out_le :
      ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((167 : ℚ) / ((167 : ℚ) - 1)) ^ S_out.card := by
    calc ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ _p ∈ S_out, ((167 : ℚ) / ((167 : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hpS).1.two_le
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp_notI : p ∉ I := (Finset.mem_sdiff.mp hp).2
            have hp_notT : p ∉ T := fun hT => hp_notI (Finset.mem_inter.mpr ⟨hpS, hT⟩)
            obtain ⟨hp_prime, hmod, hne23, hne47⟩ := hS p hpS
            have hp_ge_168 : 168 ≤ p := by
              by_contra hlt
              have hp_lt : p < 168 := by omega
              exact hp_notT (tier2_admissible_small hp_lt hp_prime hmod hne23 hne47)
            exact euler_factor_le_of_le (b := 167) (by decide) (by omega)
      _ = ((167 : ℚ) / ((167 : ℚ) - 1)) ^ S_out.card := by rw [Finset.prod_const]
  have h_pow_le :
      ((167 : ℚ) / ((167 : ℚ) - 1)) ^ S_out.card ≤
        ((167 : ℚ) / ((167 : ℚ) - 1)) ^ T_rem.card :=
    pow_le_pow_right₀ h_pivot_ge_1 h_card_le
  have h_T_rem_ge :
      ((167 : ℚ) / ((167 : ℚ) - 1)) ^ T_rem.card ≤
        ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
    calc ((167 : ℚ) / ((167 : ℚ) - 1)) ^ T_rem.card
        = ∏ _q ∈ T_rem, ((167 : ℚ) / ((167 : ℚ) - 1)) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro _ _; linarith
          · intro q hq
            have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
            obtain ⟨hq2, hq167⟩ := tier2AdmissibleSet_bounds q hqT
            exact euler_factor_le_of_le hq2 hq167
  have h_I_nonneg : (0 : ℚ) ≤ ∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S := hI_sub_S hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hpS).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  rw [← h_prod_S, ← h_prod_T]
  exact mul_le_mul_of_nonneg_right (le_trans (le_trans h_S_out_le h_pow_le) h_T_rem_ge) h_I_nonneg

private lemma tier2_euler_bound_lt_two :
    ((3 : ℚ) / ((3 : ℚ) - 1)) * ((7 : ℚ) / ((7 : ℚ) - 1)) *
      ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  unfold tier2AdmissibleSet
  norm_num

/-- Tier-2 Euler-product valuation-count lemma for `3 ∣ N ∧ ¬(5 ∣ N)`:
    if `ω(N) ≤ 9`, then at least two prime factors `p ≥ 7` of `N` satisfy `v_p(N) ≥ 4`.
    Otherwise the Euler product of `N` is bounded above by
    `(3/2) * (7/6) * ∏_{p ∈ {17,41,71,89,113,137,167}} p/(p-1) = 669803933833/335072460800 < 2`,
    contradicting `∏_{p ∣ N} p/(p-1) > 2`. -/
lemma qpn_div_3_not_div_5_two_high_exp_of_omega_le_9 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N))
    (h_le9 : N.primeFactors.card ≤ 9) :
    2 ≤ ((N.primeFactors.erase 3).filter (fun p => 4 ≤ N.factorization p)).card := by
  by_contra hlt
  set P := N.primeFactors
  set E := P.erase 3
  set H := E.filter (fun p => 4 ≤ N.factorization p)
  set L := E.filter (fun p => ¬(4 ≤ N.factorization p))
  have h3_mem : 3 ∈ P := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hH_le1 : H.card ≤ 1 := by omega
  have hE_card : E.card ≤ 8 := by
    have : E.card = P.card - 1 := Finset.card_erase_of_mem h3_mem
    omega
  have hHL_card : H.card + L.card = E.card :=
    Finset.card_filter_add_card_filter_not (s := E) (p := fun p => 4 ≤ N.factorization p)
  have h_ge7 : ∀ p ∈ E, 7 ≤ p := by
    intro p hp
    have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ P := (Finset.mem_erase.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ge3 : 3 ≤ p := qpn_prime_ge_3 h_qpn hp_mem
    have hp_ne5 : p ≠ 5 := by
      rintro rfl
      exact h5 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp_mem
    omega
  have hL_adm : ∀ p ∈ L, p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ p ≠ 23 ∧ p ≠ 47 := by
    intro p hp
    have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
    have hp_lt4 : ¬(4 ≤ N.factorization p) := (Finset.mem_filter.mp hp).2
    have hp_mem : p ∈ P := (Finset.mem_erase.mp hpE).2
    have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hpE).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp_mem
    have h_not_mod8_3 : p % 8 ≠ 3 := fun hm =>
      hp_lt4 (qpn_exp_ge_four_of_mod h_qpn h3 hp_mem (Or.inl hm))
    have h_not_mod8_5 : p % 8 ≠ 5 := fun hm =>
      hp_lt4 (qpn_exp_ge_four_of_mod h_qpn h3 hp_mem (Or.inr (Or.inl hm)))
    have h_not_mod3_1 : p % 3 ≠ 1 := fun hm =>
      hp_lt4 (qpn_exp_ge_four_of_mod h_qpn h3 hp_mem (Or.inr (Or.inr hm)))
    have h_not_mod3_0 : p % 3 ≠ 0 := by
      intro h0
      have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_prime).mp h3dvd
      exact hp_ne3 this.symm
    have hmod24 : p % 24 = 17 ∨ p % 24 = 23 := by omega
    have hne23 : p ≠ 23 := by
      rintro rfl
      exact hp_lt4 (val_23_ge_4 h_qpn hp_mem)
    have hne47 : p ≠ 47 := by
      rintro rfl
      have h6 := val_47_ge_6 h_qpn hp_mem
      omega
    exact ⟨hp_prime, hmod24, hne23, hne47⟩
  have h_prod_split :
      ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / ((3 : ℚ) - 1)) *
          ((∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) *
            (∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1)))) := by
    rw [← Finset.mul_prod_erase P (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h3_mem]
    congr 1
    exact (Finset.prod_filter_mul_prod_filter_not E (fun p => 4 ≤ N.factorization p)
      (fun p => ((p : ℚ) / ((p : ℚ) - 1)))).symm
  have h_HL_le :
      (∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1))) ≤
        ((7 : ℚ) / ((7 : ℚ) - 1)) * ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_tier2_nonneg :
        (0 : ℚ) ≤ ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (tier2AdmissibleSet_bounds q hq).1
      exact div_nonneg (by linarith) (by linarith)
    have hL_nonneg : (0 : ℚ) ≤ ∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hL_adm p hp).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    rcases Nat.eq_zero_or_pos H.card with hH0 | hHpos
    · have hH_empty : H = ∅ := Finset.card_eq_zero.mp hH0
      rw [hH_empty, Finset.prod_empty, one_mul]
      by_cases hL7 : L.card ≤ 7
      · have h_L_le := tier2_euler_prod_le hL7 hL_adm
        have h76 : (1 : ℚ) ≤ (7 : ℚ) / ((7 : ℚ) - 1) := by norm_num
        calc ∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1))
            = 1 * ∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1)) := (one_mul _).symm
          _ ≤ ((7 : ℚ) / ((7 : ℚ) - 1)) *
                ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) :=
              mul_le_mul h76 h_L_le hL_nonneg (by norm_num)
      · have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
        set q := L.min' hL_ne
        have hqL : q ∈ L := Finset.min'_mem L hL_ne
        have hqE : q ∈ E := (Finset.mem_filter.mp hqL).1
        have hq_ge7 : 7 ≤ q := h_ge7 q hqE
        have hq_le : ((q : ℚ) / ((q : ℚ) - 1)) ≤ ((7 : ℚ) / ((7 : ℚ) - 1)) :=
          euler_factor_le_of_le (b := 7) (by decide) hq_ge7
        have hLq_card : (L.erase q).card ≤ 7 := by
          rw [Finset.card_erase_of_mem hqL]
          omega
        have hLq_adm : ∀ p ∈ L.erase q,
            p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ p ≠ 23 ∧ p ≠ 47 :=
          fun p hp => hL_adm p (Finset.mem_of_mem_erase hp)
        have hLq_le := tier2_euler_prod_le hLq_card hLq_adm
        have hLq_nonneg : (0 : ℚ) ≤ ∏ p ∈ L.erase q, ((p : ℚ) / ((p : ℚ) - 1)) := by
          apply Finset.prod_nonneg
          intro p hp
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hLq_adm p hp).1.two_le
          exact div_nonneg (by linarith) (by linarith)
        rw [← Finset.mul_prod_erase L (fun p => ((p : ℚ) / ((p : ℚ) - 1))) hqL]
        exact mul_le_mul hq_le hLq_le hLq_nonneg (by norm_num)
    · have hH1 : H.card = 1 := by omega
      obtain ⟨q, hHq⟩ := Finset.card_eq_one.mp hH1
      have hqH : q ∈ H := hHq ▸ Finset.mem_singleton_self q
      have hqE : q ∈ E := (Finset.mem_filter.mp hqH).1
      have hq_ge7 : 7 ≤ q := h_ge7 q hqE
      have hq_le : ((q : ℚ) / ((q : ℚ) - 1)) ≤ ((7 : ℚ) / ((7 : ℚ) - 1)) :=
        euler_factor_le_of_le (b := 7) (by decide) hq_ge7
      have hL7 : L.card ≤ 7 := by omega
      have hL_le := tier2_euler_prod_le hL7 hL_adm
      rw [hHq, Finset.prod_singleton]
      exact mul_le_mul hq_le hL_le hL_nonneg (by norm_num)
  have h_prod_le :
      ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ((7 : ℚ) / ((7 : ℚ) - 1)) *
          ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [h_prod_split, mul_assoc]
    exact mul_le_mul_of_nonneg_left h_HL_le (by norm_num)
  have h_gt2 := qpn_prod_ratio_gt_two h_qpn
  linarith [tier2_euler_bound_lt_two]

/-! ### Part 3: `Ω(N)` Bounds -/

private lemma exactVal_of_fac_eq {N p k : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (hfac : N.factorization p = k) :
    ExactValuation p k N := by
  refine ⟨?_, ?_⟩
  · rw [← hfac]; exact Nat.ordProj_dvd N p
  · intro hnext
    have hle : k + 1 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hnext
    omega

/-- **QuadFormNeg2 Valuation-Bump Lemma for `15 ∣ N`**:
    for any obstructed small prime `q ∈ {7, 11, 13, 19, 23, 29, 31, 37, 43}` dividing a
    quasiperfect number `N` with `15 ∣ N`, the pure-kernel `QuadFormNeg2BottleneckCerts`
    obstruction certificates force an explicit valuation bump:
    `12 ≤ v_3(N) ∨ 16 ≤ v_5(N) ∨ 4 ≤ v_q(N)`. -/
theorem qpn_div15_small_prime_valuation_bump_of_cert
    (h_obs : UALBF.Certificate.QuadFormNeg2BottleneckCerts.QuadFormNeg2ObstructedPrimesRefuted)
    {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h15 : 15 ∣ N) (hq_dvd : q ∣ N)
    (hq_mem : q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨
      q = 42 + 1) :
    12 ≤ N.factorization 3 ∨ 16 ≤ N.factorization 5 ∨ 4 ≤ N.factorization q := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hv3_lt, hv5_lt, hvq_lt⟩ := hnone
  have hN : N ≠ 0 := h_qpn.1.ne'
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide : 3 ∣ 15) h15, hN⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide : 5 ∣ 15) h15, hN⟩
  have hv3 : N.factorization 3 = 4 := by
    by_contra hne
    have := val_3_ne_4_imp_ge_12 h_qpn h3_mem hne
    omega
  have hv5 : N.factorization 5 = 6 := by
    by_contra hne
    have := val_5_ne_6_imp_ge_16 h_qpn h5_mem hne
    omega
  have h3e : ExactValuation 3 4 N := exactVal_of_fac_eq hN (by decide) hv3
  have h5e : ExactValuation 5 6 N := exactVal_of_fac_eq hN (by decide) hv5
  have hq_prime : q.Prime := by
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hq_pf : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, hN⟩
  have hvq : N.factorization q = 2 := by
    have hge2 := qpn_factorization_ge_two h_qpn hq_pf
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q
    omega
  obtain ⟨h7875, h12375, h14625, h21375, h25875, h32625, h34875, h41625, h48375⟩ := h_obs
  open UALBF.Certificate.QuadFormNeg2BottleneckCerts in
  rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 7) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h7875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 11) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h12375 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 13) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h14625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 19) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h21375 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 23) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h25875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 29) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h32625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 31) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h34875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 37) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h41625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime (42 + 1)) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h48375 h_qpn hq.1 hq.2

/-- Direct `Ω(N) ≥ 22` lower bound for `15 ∣ N` whenever any obstructed small prime
    `q ∈ {7, 11, 13, 19, 23, 29, 31, 37, 43}` divides `N`, parameterized on
    `QuadFormNeg2ObstructedPrimesRefuted` (instantiated unconditionally in
    `QuasiperfectCerts/MultiplicityBoundsCert.lean`). -/
theorem qpn_bigOmega_ge_22_div_15_of_small_prime_of_cert
    (h_obs : UALBF.Certificate.QuadFormNeg2BottleneckCerts.QuadFormNeg2ObstructedPrimesRefuted)
    {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h15 : 15 ∣ N) (hq_dvd : q ∣ N)
    (hq_mem : q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨
      q = 42 + 1) :
    22 ≤ N.factorization.sum (fun _ k => k) := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_mem_erase : 5 ∈ N.primeFactors.erase 3 :=
    Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have hv5 : 6 ≤ N.factorization 5 := val_5_ge_6 h_qpn h5_mem
  have h7 := qpn_hagis1982_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
    omega
  have h_sum_split :
      N.factorization.sum (fun _ k => k) =
        N.factorization 3 + N.factorization 5 + ∑ p ∈ R, N.factorization p := by
    change ∑ p ∈ N.primeFactors, N.factorization p =
      N.factorization 3 + N.factorization 5 + ∑ p ∈ R, N.factorization p
    rw [← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem,
        ← Finset.add_sum_erase (N.primeFactors.erase 3) (fun p => N.factorization p) h5_mem_erase]
    dsimp only [R]
    omega
  have h_rest : 2 * R.card ≤ ∑ p ∈ R, N.factorization p := by
    calc 2 * R.card
        = ∑ _p ∈ R, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ R, N.factorization p :=
          Finset.sum_le_sum fun p hp =>
            qpn_factorization_ge_two h_qpn
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  rcases qpn_div15_small_prime_valuation_bump_of_cert h_obs h_qpn h15 hq_dvd hq_mem with
      hv3_12 | hv5_16 | hvq_4
  · omega
  · omega
  · have hq_prime : q.Prime := by
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hq_ne3 : q ≠ 3 := by
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hq_ne5 : q ≠ 5 := by
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hqR : q ∈ R := Finset.mem_erase.mpr ⟨hq_ne5, Finset.mem_erase.mpr ⟨hq_ne3,
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, h_qpn.1.ne'⟩⟩⟩
    have hq_split :
        ∑ p ∈ R, N.factorization p = N.factorization q + ∑ p ∈ R.erase q, N.factorization p :=
      (Finset.add_sum_erase R (fun p => N.factorization p) hqR).symm
    have hRq_card : 4 ≤ (R.erase q).card := by
      rw [Finset.card_erase_of_mem hqR]; omega
    have h_rest_q : 2 * (R.erase q).card ≤ ∑ p ∈ R.erase q, N.factorization p := by
      calc 2 * (R.erase q).card
          = ∑ _p ∈ R.erase q, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ R.erase q, N.factorization p :=
            Finset.sum_le_sum fun p hp =>
              qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
    omega

/-- Structural dichotomy for `15 ∣ N`: every quasiperfect number divisible by `15`
    escapes the minimal 7-prime configuration (`ω = 7, v_3 = 4, v_5 = 6, v_p = 2`
    for all five remaining primes), parameterized by the `Div15Omega20Refuted` hypothesis. -/
private lemma qpn_div_15_not_minimal_config {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) :
    8 ≤ N.primeFactors.card ∨
    12 ≤ N.factorization 3 ∨
    16 ≤ N.factorization 5 ∨
    ∃ p ∈ (N.primeFactors.erase 3).erase 5, 4 ≤ N.factorization p := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hcard_lt, hv3_lt, hv5_lt, hrest_lt⟩ := hnone
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h7 := qpn_hagis1982_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  have hcard : N.primeFactors.card = 7 := by omega
  have hv3 : N.factorization 3 = 4 := by
    by_contra hne
    have := val_3_ne_4_imp_ge_12 h_qpn h3_mem hne
    omega
  have hv5 : N.factorization 5 = 6 := by
    by_contra hne
    have := val_5_ne_6_imp_ge_16 h_qpn h5_mem hne
    omega
  have hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2 := by
    intro p hp
    have hp_pf : p ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hge2 := qpn_factorization_ge_two h_qpn hp_pf
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
    have hlt4 := hrest_lt p hp
    omega
  exact h_div15 h_qpn h3_mem h5_mem hcard hv3 hv5 hv_rest

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `Ω(N) ≥ 22`, parameterized by `Div15Omega20Refuted`.
    Every subcase escaping the refuted minimal configuration `(ω = 7, v_3 = 4, v_5 = 6, v_p = 2)`
    satisfies `Ω(N) ≥ min(4 + 6 + 6 * 2, 12 + 6 + 5 * 2, 4 + 16 + 5 * 2, 4 + 6 + 4 + 4 * 2) = 22`. -/
theorem qpn_bigOmega_ge_22_div_15_of_refuted {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) :
    22 ≤ N.factorization.sum (fun _ k => k) := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_mem_erase : 5 ∈ N.primeFactors.erase 3 :=
    Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have hv5 : 6 ≤ N.factorization 5 := val_5_ge_6 h_qpn h5_mem
  have h7 := qpn_hagis1982_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
    omega
  have h_sum_split :
      N.factorization.sum (fun _ k => k) =
        N.factorization 3 + N.factorization 5 + ∑ p ∈ R, N.factorization p := by
    change ∑ p ∈ N.primeFactors, N.factorization p =
      N.factorization 3 + N.factorization 5 + ∑ p ∈ R, N.factorization p
    rw [← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem,
        ← Finset.add_sum_erase (N.primeFactors.erase 3) (fun p => N.factorization p) h5_mem_erase]
    dsimp only [R]
    omega
  have h_rest : 2 * R.card ≤ ∑ p ∈ R, N.factorization p := by
    calc 2 * R.card
        = ∑ _p ∈ R, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ R, N.factorization p :=
          Finset.sum_le_sum fun p hp =>
            qpn_factorization_ge_two h_qpn
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  rcases qpn_div_15_not_minimal_config h_qpn h15 h_div15 with h8 | hv3_12 | hv5_16 | ⟨q, hqR, hvq4⟩
  · have hR6 : 6 ≤ R.card := by
      rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
      omega
    omega
  · omega
  · omega
  · have hqR' : q ∈ R := hqR
    have hq_split :
        ∑ p ∈ R, N.factorization p = N.factorization q + ∑ p ∈ R.erase q, N.factorization p :=
      (Finset.add_sum_erase R (fun p => N.factorization p) hqR').symm
    have hRq_card : 4 ≤ (R.erase q).card := by
      rw [Finset.card_erase_of_mem hqR']
      omega
    have h_rest_q : 2 * (R.erase q).card ≤ ∑ p ∈ R.erase q, N.factorization p := by
      calc 2 * (R.erase q).card
          = ∑ _p ∈ R.erase q, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ R.erase q, N.factorization p :=
            Finset.sum_le_sum fun p hp =>
              qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
    omega

/-- Branch `3 ∣ N` and `¬(5 ∣ N)`: `Ω(N) ≥ 22`.
    Uses `qpn_div_3_not_div_5_omega_ge_8` (`ω(N) ≥ 8`): if `ω(N) ≥ 10`, then
    `Ω(N) ≥ 4 + 9 * 2 = 22`; if `ω(N) ∈ {8, 9}`, the Tier-2 Euler-product lemma forces
    at least two primes `p₁, p₂ ≥ 7` with `v_{p_i}(N) ≥ 4`, giving
    `Ω(N) ≥ 4 + 4 + 4 + 5 * 2 = 22`. -/
theorem qpn_bigOmega_ge_22_div_3_not_div_5_of_omega {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) (h8 : 8 ≤ N.primeFactors.card) :
    22 ≤ N.factorization.sum (fun _ k => k) := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  by_cases h_le9 : N.primeFactors.card ≤ 9
  · have h_high2 := qpn_div_3_not_div_5_two_high_exp_of_omega_le_9 h_qpn h3 h5 h_le9
    set H := (N.primeFactors.erase 3).filter (fun p => 4 ≤ N.factorization p)
    obtain ⟨p1, hp1H, p2, hp2H, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    have hp1E : p1 ∈ N.primeFactors.erase 3 := (Finset.mem_filter.mp hp1H).1
    have hp1_val : 4 ≤ N.factorization p1 := (Finset.mem_filter.mp hp1H).2
    have hp2E : p2 ∈ N.primeFactors.erase 3 := (Finset.mem_filter.mp hp2H).1
    have hp2_val : 4 ≤ N.factorization p2 := (Finset.mem_filter.mp hp2H).2
    have hp2_mem_erase : p2 ∈ (N.primeFactors.erase 3).erase p1 :=
      Finset.mem_erase.mpr ⟨hp12.symm, hp2E⟩
    set R := ((N.primeFactors.erase 3).erase p1).erase p2
    have hR_card : 5 ≤ R.card := by
      rw [Finset.card_erase_of_mem hp2_mem_erase,
          Finset.card_erase_of_mem hp1E,
          Finset.card_erase_of_mem h3_mem]
      omega
    have h_sum_split :
        N.factorization.sum (fun _ k => k) =
          N.factorization 3 + N.factorization p1 + N.factorization p2 +
            ∑ p ∈ R, N.factorization p := by
      change ∑ p ∈ N.primeFactors, N.factorization p =
        N.factorization 3 + N.factorization p1 + N.factorization p2 +
          ∑ p ∈ R, N.factorization p
      rw [← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem,
          ← Finset.add_sum_erase (N.primeFactors.erase 3) (fun p => N.factorization p) hp1E,
          ← Finset.add_sum_erase ((N.primeFactors.erase 3).erase p1)
              (fun p => N.factorization p) hp2_mem_erase]
      dsimp only [R]
      omega
    have h_rest : 2 * R.card ≤ ∑ p ∈ R, N.factorization p := by
      calc 2 * R.card
          = ∑ _p ∈ R, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ R, N.factorization p :=
            Finset.sum_le_sum fun p hp =>
              qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
    omega
  · have h_erase_card : 9 ≤ (N.primeFactors.erase 3).card := by
      rw [Finset.card_erase_of_mem h3_mem]
      omega
    have h_sum_split :
        N.factorization.sum (fun _ k => k) =
          N.factorization 3 + ∑ p ∈ N.primeFactors.erase 3, N.factorization p := by
      unfold Finsupp.sum
      exact (Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem).symm
    have h_rest : 2 * (N.primeFactors.erase 3).card ≤
        ∑ p ∈ N.primeFactors.erase 3, N.factorization p := by
      calc 2 * (N.primeFactors.erase 3).card
          = ∑ _p ∈ N.primeFactors.erase 3, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ N.primeFactors.erase 3, N.factorization p :=
            Finset.sum_le_sum fun p hp =>
              qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
    omega

/-- Branch `3 ∣ N`: `Ω(N) ≥ 16` (since `v_3(N) ≥ 4`, `v_p(N) ≥ 2` for all `p ∣ N`,
    and `ω(N) ≥ 7`, giving `4 + 6 * 2 = 16`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_16_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    16 ≤ N.factorization.sum (fun _ k => k) := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have h7 := qpn_hagis1982_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  have h_erase_card : 6 ≤ (N.primeFactors.erase 3).card := by
    rw [Finset.card_erase_of_mem h3_mem]
    omega
  have h_sum_split :
      N.factorization.sum (fun _ k => k) =
        N.factorization 3 + ∑ p ∈ N.primeFactors.erase 3, N.factorization p := by
    unfold Finsupp.sum
    exact (Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem).symm
  have h_rest : 2 * (N.primeFactors.erase 3).card ≤
      ∑ p ∈ N.primeFactors.erase 3, N.factorization p := by
    calc 2 * (N.primeFactors.erase 3).card
        = ∑ _p ∈ N.primeFactors.erase 3, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors.erase 3, N.factorization p :=
          Finset.sum_le_sum fun p hp =>
            qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
  omega

/-- Branch `gcd(N, 3) = 1` and `5 ∣ N`: `Ω(N) ≥ 36` via the exact rational
    Lagrangian multiplicity bound (`M = 20`, `r = 28/25`, `P_cut = 89`, forced
    prime `5`, and 10 additional deficit primes = 11 total). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_36_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    36 ≤ N.factorization.sum (fun _ k => k) := by
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h_excl : ∀ p ∈ ([2, 3] : List ℕ), p ∉ N.primeFactors := by
    intro p hp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have := qpn_prime_ge_3 h_qpn hmem; omega
    · have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hmem
      have h3_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd h3_dvd (dvd_refl 3)
      rw [h_coprime] at h3_gcd
      exact absurd (Nat.le_of_dvd (by decide) h3_gcd) (by decide)
  exact qpn_bigOmega_ge_of_cert
    (M := 20) (P_cut := 89) (r_num := 28) (r_den := 25) (target := 36)
    (v_min := uncondPrimeFloor)
    (forced := [5])
    (deficits := [7, 11, 13, 17, 23, 31, 41, 43, 71, 73])
    (excluded_branch := [2, 3])
    h_qpn (by decide) (by decide) (by decide) (by decide)
    (fun _ hp => uncondPrimeFloor_sound h_qpn hp)
    (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact h5_mem)
    h_excl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Branch `gcd(N, 3) = 1`: `Ω(N) ≥ 20`
    (since `ω(N) ≥ 10` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_20_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    20 ≤ N.factorization.sum (fun _ k => k) := by
  have h10 := qpn_coprime_3_omega_bound h_qpn h_coprime
  simp only [UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at h10
  have h_sum : 2 * N.primeFactors.card ≤ N.factorization.sum (fun _ k => k) := by
    change 2 * N.primeFactors.card ≤ ∑ p ∈ N.primeFactors, N.factorization p
    calc 2 * N.primeFactors.card
        = ∑ _p ∈ N.primeFactors, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors, N.factorization p :=
          Finset.sum_le_sum fun p hp => qpn_factorization_ge_two h_qpn hp
  omega

/-- Branch `gcd(N, 3) = 1` and `5 ∣ N`: `Ω(N) ≥ 24`
    (corollary of `qpn_bigOmega_ge_36_div_5_coprime_3`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_24_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    24 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_36_div_5_coprime_3 h_qpn h_coprime h5)

/-- Branch `gcd(N, 3) = 1` and `5 ∣ N`: `Ω(N) ≥ 22`
    (corollary of `qpn_bigOmega_ge_36_div_5_coprime_3`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_22_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    22 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_36_div_5_coprime_3 h_qpn h_coprime h5)

/-- Branch `gcd(N, 3) = 1` and `5 ∣ N`: `Ω(N) ≥ 20` (corollary of `qpn_bigOmega_ge_22_div_5_coprime_3`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_20_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    20 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_22_div_5_coprime_3 h_qpn h_coprime h5)

/-- Branch `gcd(N, 15) = 1`: `Ω(N) ≥ 84` via the exact rational Lagrangian
    multiplicity bound (`M = 20`, `r = 53/50`, `P_cut = 173`, 20 deficit primes)
    combined with `2 ∣ Ω(N)`. -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_84_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    84 ≤ N.factorization.sum (fun _ k => k) := by
  have h_excl : ∀ p ∈ ([2, 3, 5] : List ℕ), p ∉ N.primeFactors := by
    intro p hp hmem
    have h7 := qpn_coprime_15_primes_ge_7 h_qpn h_coprime p hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  exact qpn_bigOmega_ge_even_of_cert
    (M := 20) (P_cut := 173) (r_num := 53) (r_den := 50) (target := 84)
    (v_min := uncondPrimeFloor)
    (forced := [])
    (deficits := [7, 11, 13, 17, 19, 23, 31, 41, 43, 47, 67, 71, 73, 79, 83, 89, 97, 103, 127, 167])
    (excluded_branch := [2, 3, 5])
    h_qpn (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hp => uncondPrimeFloor_sound h_qpn hp)
    (fun _ hp => by simp at hp)
    h_excl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Branch `gcd(N, 15) = 1`: `Ω(N) ≥ 32`
    (corollary of `qpn_bigOmega_ge_84_coprime_15`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_32_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    32 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_84_coprime_15 h_qpn h_coprime)

/-- Branch `gcd(N, 15) = 1`: `Ω(N) ≥ 30` (corollary of `qpn_bigOmega_ge_32_coprime_15`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_30_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    30 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_32_coprime_15 h_qpn h_coprime)

/-- Branch `gcd(N, 21) = 1`: `Ω(N) ≥ 36` (splits on `5 ∣ N`: `qpn_bigOmega_ge_36_div_5_coprime_3`
    when `5 ∣ N`, and `qpn_bigOmega_ge_84_coprime_15` when `¬(5 ∣ N)`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_bigOmega_ge_36_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) :
    36 ≤ N.factorization.sum (fun _ k => k) := by
  have h_cop3 : N.gcd 3 = 1 :=
    Nat.eq_one_of_dvd_one (h_coprime ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 3 ∣ 21))
  by_cases h5 : 5 ∣ N
  · exact qpn_bigOmega_ge_36_div_5_coprime_3 h_qpn h_cop3 h5
  · have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop3' : N.Coprime 3 := h_cop3
    have h_cop15 : N.gcd 15 = 1 := h_cop3'.mul_right h_cop5
    exact le_trans (by omega) (qpn_bigOmega_ge_84_coprime_15 h_qpn h_cop15)

/-- Branch `gcd(N, 21) = 1`: `Ω(N) ≥ 24` (corollary of `qpn_bigOmega_ge_36_coprime_21`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_24_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) :
    24 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_36_coprime_21 h_qpn h_coprime)

/-- Branch `gcd(N, 105) = 1`: `Ω(N) ≥ 84` (from `gcd(N, 15) = 1` and
    `qpn_bigOmega_ge_84_coprime_15`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_bigOmega_ge_84_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) :
    84 ≤ N.factorization.sum (fun _ k => k) := by
  have h_cop15 : N.gcd 15 = 1 :=
    Nat.eq_one_of_dvd_one (h_coprime ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 15 ∣ 105))
  exact qpn_bigOmega_ge_84_coprime_15 h_qpn h_cop15

/-- Branch `gcd(N, 105) = 1`: `Ω(N) ≥ 54` (corollary of `qpn_bigOmega_ge_84_coprime_105`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_54_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) :
    54 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_84_coprime_105 h_qpn h_coprime)

/-- Branch `gcd(N, 1155) = 1`: `Ω(N) ≥ 84` (from `ω(N) ≥ 42` and `v_p(N) ≥ 2`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_bigOmega_ge_84_coprime_1155 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 1155 = 1) :
    84 ≤ N.factorization.sum (fun _ k => k) := by
  have h42 := UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42 h_qpn h_coprime
  have h_sum : 2 * N.primeFactors.card ≤ N.factorization.sum (fun _ k => k) := by
    change 2 * N.primeFactors.card ≤ ∑ p ∈ N.primeFactors, N.factorization p
    calc 2 * N.primeFactors.card
        = ∑ _p ∈ N.primeFactors, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors, N.factorization p :=
          Finset.sum_le_sum fun p hp => qpn_factorization_ge_two h_qpn hp
  omega

/-- Branch `gcd(N, 15015) = 1`: `Ω(N) ≥ 124` (from `ω(N) ≥ 62` and `v_p(N) ≥ 2`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_bigOmega_ge_124_coprime_15015 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15015 = 1) :
    124 ≤ N.factorization.sum (fun _ k => k) := by
  have h62 := qpn_coprime_15015_omega_bound h_qpn h_coprime
  have h_sum : 2 * N.primeFactors.card ≤ N.factorization.sum (fun _ k => k) := by
    change 2 * N.primeFactors.card ≤ ∑ p ∈ N.primeFactors, N.factorization p
    calc 2 * N.primeFactors.card
        = ∑ _p ∈ N.primeFactors, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors, N.factorization p :=
          Finset.sum_le_sum fun p hp => qpn_factorization_ge_two h_qpn hp
  omega

/-! ### Part 4: `τ(N)` (`N.divisors.card`) Bounds -/

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `τ(N) ≥ 14175 = 5 * 7 * 5 * 3^4`,
    parameterized by `Div15Omega20Refuted`.
    Every subcase escaping the refuted minimal configuration `(ω = 7, v_3 = 4, v_5 = 6, v_p = 2)`
    satisfies `τ(N) ≥ min(5 * 7 * 3^6, 13 * 7 * 3^5, 5 * 17 * 3^5, 5 * 7 * 5 * 3^4) = 14175`. -/
theorem qpn_tau_ge_14175_div_15_of_refuted {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) :
    14175 ≤ N.divisors.card := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_mem_erase : 5 ∈ N.primeFactors.erase 3 :=
    Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hv3 : 5 ≤ N.factorization 3 + 1 := by
    have := val_3_ge_4 h_qpn h3_mem
    omega
  have hv5 : 7 ≤ N.factorization 5 + 1 := by
    have := val_5_ge_6 h_qpn h5_mem
    omega
  have h7 := qpn_hagis1982_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
    omega
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
      ← Finset.mul_prod_erase (N.primeFactors.erase 3)
          (fun p => N.factorization p + 1) h5_mem_erase]
  have h_rest : 3 ^ R.card ≤ ∏ p ∈ R, (N.factorization p + 1) := by
    calc 3 ^ R.card
        = ∏ _p ∈ R, 3 := by simp
      _ ≤ ∏ p ∈ R, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
            omega
  rcases qpn_div_15_not_minimal_config h_qpn h15 h_div15 with h8 | hv3_12 | hv5_16 | ⟨q, hqR, hvq4⟩
  · have hR6 : 6 ≤ R.card := by
      rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
      omega
    have h_pow : 3 ^ 6 ≤ 3 ^ R.card := Nat.pow_le_pow_right (by omega) hR6
    have h_mul := Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (le_trans h_pow h_rest))
    have h_le : 14175 ≤ 5 * (7 * 3 ^ 6) := by norm_num
    exact le_trans h_le h_mul
  · have hv3_13 : 13 ≤ N.factorization 3 + 1 := by omega
    have h_pow : 3 ^ 5 ≤ 3 ^ R.card := Nat.pow_le_pow_right (by omega) hR_card
    have h_mul := Nat.mul_le_mul hv3_13 (Nat.mul_le_mul hv5 (le_trans h_pow h_rest))
    have h_le : 14175 ≤ 13 * (7 * 3 ^ 5) := by norm_num
    exact le_trans h_le h_mul
  · have hv5_17 : 17 ≤ N.factorization 5 + 1 := by omega
    have h_pow : 3 ^ 5 ≤ 3 ^ R.card := Nat.pow_le_pow_right (by omega) hR_card
    have h_mul := Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5_17 (le_trans h_pow h_rest))
    have h_le : 14175 ≤ 5 * (17 * 3 ^ 5) := by norm_num
    exact le_trans h_le h_mul
  · have hqR' : q ∈ R := hqR
    rw [← Finset.mul_prod_erase R (fun p => N.factorization p + 1) hqR']
    have hvq5 : 5 ≤ N.factorization q + 1 := by omega
    have hRq_card : 4 ≤ (R.erase q).card := by
      rw [Finset.card_erase_of_mem hqR']
      omega
    have h_rest_q : 3 ^ (R.erase q).card ≤ ∏ p ∈ R.erase q, (N.factorization p + 1) := by
      calc 3 ^ (R.erase q).card
          = ∏ _p ∈ R.erase q, 3 := by simp
        _ ≤ ∏ p ∈ R.erase q, (N.factorization p + 1) :=
            Finset.prod_le_prod' fun p hp => by
              have := qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
              omega
    have h_pow : 3 ^ 4 ≤ 3 ^ (R.erase q).card := Nat.pow_le_pow_right (by omega) hRq_card
    have h_mul :=
      Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (Nat.mul_le_mul hvq5 (le_trans h_pow h_rest_q)))
    norm_num at h_mul
    exact h_mul

/-- Branch `3 ∣ N` and `¬(5 ∣ N)`: `τ(N) ≥ 30375 = 5 * 5 * 5 * 3^5`.
    If `ω(N) ≥ 10`, `τ(N) ≥ 5 * 3^9 = 98415 ≥ 30375`; if `ω(N) ∈ {8, 9}`,
    the Tier-2 Euler-product lemma forces two primes `p₁, p₂ ≥ 7` with `v_{p_i}(N) ≥ 4`,
    giving `τ(N) ≥ 5 * 5 * 5 * 3^5 = 30375`. -/
theorem qpn_tau_ge_30375_div_3_not_div_5_of_omega {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) (h8 : 8 ≤ N.primeFactors.card) :
    30375 ≤ N.divisors.card := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 5 ≤ N.factorization 3 + 1 := by
    have := val_3_ge_4 h_qpn h3_mem
    omega
  by_cases h_le9 : N.primeFactors.card ≤ 9
  · have h_high2 := qpn_div_3_not_div_5_two_high_exp_of_omega_le_9 h_qpn h3 h5 h_le9
    set H := (N.primeFactors.erase 3).filter (fun p => 4 ≤ N.factorization p)
    obtain ⟨p1, hp1H, p2, hp2H, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    have hp1E : p1 ∈ N.primeFactors.erase 3 := (Finset.mem_filter.mp hp1H).1
    have hp1_val : 5 ≤ N.factorization p1 + 1 := by
      have := (Finset.mem_filter.mp hp1H).2
      omega
    have hp2E : p2 ∈ N.primeFactors.erase 3 := (Finset.mem_filter.mp hp2H).1
    have hp2_val : 5 ≤ N.factorization p2 + 1 := by
      have := (Finset.mem_filter.mp hp2H).2
      omega
    have hp2_mem_erase : p2 ∈ (N.primeFactors.erase 3).erase p1 :=
      Finset.mem_erase.mpr ⟨hp12.symm, hp2E⟩
    set R := ((N.primeFactors.erase 3).erase p1).erase p2
    have hR_card : 5 ≤ R.card := by
      rw [Finset.card_erase_of_mem hp2_mem_erase,
          Finset.card_erase_of_mem hp1E,
          Finset.card_erase_of_mem h3_mem]
      omega
    rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
        ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
        ← Finset.mul_prod_erase (N.primeFactors.erase 3)
            (fun p => N.factorization p + 1) hp1E,
        ← Finset.mul_prod_erase ((N.primeFactors.erase 3).erase p1)
            (fun p => N.factorization p + 1) hp2_mem_erase]
    have h_rest : 3 ^ R.card ≤ ∏ p ∈ R, (N.factorization p + 1) := by
      calc 3 ^ R.card
          = ∏ _p ∈ R, 3 := by simp
        _ ≤ ∏ p ∈ R, (N.factorization p + 1) :=
            Finset.prod_le_prod' fun p hp => by
              have := qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
              omega
    have h_pow : 3 ^ 5 ≤ 3 ^ R.card := Nat.pow_le_pow_right (by omega) hR_card
    have h_mul :=
      Nat.mul_le_mul hv3 (Nat.mul_le_mul hp1_val (Nat.mul_le_mul hp2_val (le_trans h_pow h_rest)))
    norm_num at h_mul
    exact h_mul
  · have h_erase_card : 9 ≤ (N.primeFactors.erase 3).card := by
      rw [Finset.card_erase_of_mem h3_mem]
      omega
    rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
        ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
    have h_rest : 3 ^ (N.primeFactors.erase 3).card ≤
        ∏ p ∈ N.primeFactors.erase 3, (N.factorization p + 1) := by
      calc 3 ^ (N.primeFactors.erase 3).card
          = ∏ _p ∈ N.primeFactors.erase 3, 3 := by simp
        _ ≤ ∏ p ∈ N.primeFactors.erase 3, (N.factorization p + 1) :=
            Finset.prod_le_prod' fun p hp => by
              have := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
              omega
    have h_pow : 3 ^ 9 ≤ 3 ^ (N.primeFactors.erase 3).card :=
      Nat.pow_le_pow_right (by omega) h_erase_card
    have h_mul := Nat.mul_le_mul hv3 (le_trans h_pow h_rest)
    have h_le : 30375 ≤ 5 * 3 ^ 9 := by norm_num
    exact le_trans h_le h_mul

/-- Branch `3 ∣ N`: `τ(N) ≥ 3645 = 5 * 3^6`. -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_3645_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    3645 ≤ N.divisors.card := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 5 ≤ N.factorization 3 + 1 := by
    have := val_3_ge_4 h_qpn h3_mem
    omega
  have h7 := qpn_hagis1982_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  have h_erase_card : 6 ≤ (N.primeFactors.erase 3).card := by
    rw [Finset.card_erase_of_mem h3_mem]
    omega
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
  have h_rest : 3 ^ (N.primeFactors.erase 3).card ≤
      ∏ p ∈ N.primeFactors.erase 3, (N.factorization p + 1) := by
    calc 3 ^ (N.primeFactors.erase 3).card
        = ∏ _p ∈ N.primeFactors.erase 3, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors.erase 3, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
            omega
  have h_pow : 3 ^ 6 ≤ 3 ^ (N.primeFactors.erase 3).card :=
    Nat.pow_le_pow_right (by omega) h_erase_card
  have h_mul := Nat.mul_le_mul hv3 (le_trans h_pow h_rest)
  norm_num at h_mul
  exact h_mul

/-- Branch `gcd(N, 3) = 1` and `5 ∣ N`: `τ(N) ≥ 126413` via the exact rational
    Lagrangian divisor-count bound (`M = 89`, `K = 2`, `P_cut = 43`, forced
    prime `5`, and 7 additional deficit primes = 8 total). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_126413_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    126413 ≤ N.divisors.card := by
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h_excl : ∀ p ∈ ([2, 3] : List ℕ), p ∉ N.primeFactors := by
    intro p hp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have := qpn_prime_ge_3 h_qpn hmem; omega
    · have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hmem
      have h3_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd h3_dvd (dvd_refl 3)
      rw [h_coprime] at h3_gcd
      exact absurd (Nat.le_of_dvd (by decide) h3_gcd) (by decide)
  exact qpn_tau_ge_of_cert
    (M := 89) (K := 2) (P_cut := 43) (target := 126413)
    (v_min := uncondPrimeFloor)
    (forced := [5])
    (deficits := [7, 11, 13, 17, 23, 31, 41])
    (excluded_branch := [2, 3])
    h_qpn (by decide) (by decide)
    (fun _ hp => uncondPrimeFloor_sound h_qpn hp)
    (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact h5_mem)
    h_excl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Branch `gcd(N, 3) = 1`: `τ(N) ≥ 59049 = 3^10`
    (since `ω(N) ≥ 10` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_59049_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    59049 ≤ N.divisors.card := by
  have h10 := qpn_coprime_3_omega_bound h_qpn h_coprime
  simp only [UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at h10
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne']
  have h_rest : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
    calc 3 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn hp
            omega
  have h_pow : 3 ^ 10 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) h10
  exact le_trans (by norm_num : 59049 ≤ 3 ^ 10) (le_trans h_pow h_rest)

/-- Branch `gcd(N, 3) = 1` and `5 ∣ N`: `τ(N) ≥ 137781 = 7 * 3^9`
    (since `v_5(N) ≥ 6`, `ω(N) ≥ 10`, and `v_p(N) ≥ 2` for all `p ∣ N`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_137781_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    137781 ≤ N.divisors.card := by
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have hv5 : 7 ≤ N.factorization 5 + 1 := by
    have := val_5_ge_6 h_qpn h5_mem
    omega
  have h10 := qpn_coprime_3_omega_bound h_qpn h_coprime
  simp only [UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at h10
  have h_erase_card : 9 ≤ (N.primeFactors.erase 5).card := by
    rw [Finset.card_erase_of_mem h5_mem]
    omega
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h5_mem]
  have h_rest : 3 ^ (N.primeFactors.erase 5).card ≤
      ∏ p ∈ N.primeFactors.erase 5, (N.factorization p + 1) := by
    calc 3 ^ (N.primeFactors.erase 5).card
        = ∏ _p ∈ N.primeFactors.erase 5, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors.erase 5, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
            omega
  have h_pow : 3 ^ 9 ≤ 3 ^ (N.primeFactors.erase 5).card :=
    Nat.pow_le_pow_right (by omega) h_erase_card
  have h_mul := Nat.mul_le_mul hv5 (le_trans h_pow h_rest)
  norm_num at h_mul
  exact h_mul

/-- Branch `gcd(N, 3) = 1` and `5 ∣ N`: `τ(N) ≥ 45927 = 7 * 3^8`
    (corollary of `qpn_tau_ge_137781_div_5_coprime_3`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_45927_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    45927 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_137781_div_5_coprime_3 h_qpn h_coprime h5)

/-- Branch `gcd(N, 3) = 1` and `5 ∣ N`: `τ(N) ≥ 15309 = 7 * 3^7`
    (corollary of `qpn_tau_ge_45927_div_5_coprime_3`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_15309_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    15309 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_45927_div_5_coprime_3 h_qpn h_coprime h5)

/-- Branch `gcd(N, 15) = 1`: `τ(N) ≥ 342566866811` via the exact rational
    Lagrangian divisor-count bound (`M = 225`, `K = 2`, `P_cut = 103`,
    and 16 deficit primes). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_342566866811_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    342566866811 ≤ N.divisors.card := by
  have h_excl : ∀ p ∈ ([2, 3, 5] : List ℕ), p ∉ N.primeFactors := by
    intro p hp hmem
    have h7 := qpn_coprime_15_primes_ge_7 h_qpn h_coprime p hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  exact qpn_tau_ge_of_cert
    (M := 225) (K := 2) (P_cut := 103) (target := 342566866811)
    (v_min := uncondPrimeFloor)
    (forced := [])
    (deficits := [7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 67, 71, 73, 89, 97])
    (excluded_branch := [2, 3, 5])
    h_qpn (by decide) (by decide)
    (fun _ hp => uncondPrimeFloor_sound h_qpn hp)
    (fun _ hp => by simp at hp)
    h_excl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Branch `gcd(N, 15) = 1`: `τ(N) ≥ 43046721 = 3^16`
    (corollary of `qpn_tau_ge_342566866811_coprime_15`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_43046721_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    43046721 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_342566866811_coprime_15 h_qpn h_coprime)

/-- Branch `gcd(N, 15) = 1`: `τ(N) ≥ 14348907 = 3^15`
    (corollary of `qpn_tau_ge_43046721_coprime_15`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_14348907_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    14348907 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_43046721_coprime_15 h_qpn h_coprime)

/-- Branch `gcd(N, 21) = 1`: `τ(N) ≥ 1240029 = 7 * 3^11`
    (splits on `5 ∣ N`: `v_5(N) ≥ 6` and `ω(N) ≥ 12` when `5 ∣ N`, and
    `qpn_tau_ge_342566866811_coprime_15` when `¬(5 ∣ N)`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_tau_ge_1240029_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) :
    1240029 ≤ N.divisors.card := by
  by_cases h5 : 5 ∣ N
  · have h5_mem : 5 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
    have hv5 : 7 ≤ N.factorization 5 + 1 := by
      have := val_5_ge_6 h_qpn h5_mem
      omega
    have h12 := UALBF.QPN.HagisCohen.qpn_coprime_21_omega_ge_12 h_qpn h_coprime
    have h_erase_card : 11 ≤ (N.primeFactors.erase 5).card := by
      rw [Finset.card_erase_of_mem h5_mem]
      omega
    rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
        ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h5_mem]
    have h_rest : 3 ^ (N.primeFactors.erase 5).card ≤
        ∏ p ∈ N.primeFactors.erase 5, (N.factorization p + 1) := by
      calc 3 ^ (N.primeFactors.erase 5).card
          = ∏ _p ∈ N.primeFactors.erase 5, 3 := by simp
        _ ≤ ∏ p ∈ N.primeFactors.erase 5, (N.factorization p + 1) :=
            Finset.prod_le_prod' fun p hp => by
              have := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
              omega
    have h_pow : 3 ^ 11 ≤ 3 ^ (N.primeFactors.erase 5).card :=
      Nat.pow_le_pow_right (by omega) h_erase_card
    have h_mul := Nat.mul_le_mul hv5 (le_trans h_pow h_rest)
    exact le_trans (by decide : 1240029 ≤ 7 * 3 ^ 11) h_mul
  · have h_cop3 : N.gcd 3 = 1 :=
      Nat.eq_one_of_dvd_one (h_coprime ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 3 ∣ 21))
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop3' : N.Coprime 3 := h_cop3
    have h_cop15 : N.gcd 15 = 1 := h_cop3'.mul_right h_cop5
    exact le_trans (by decide : 1240029 ≤ 342566866811)
      (qpn_tau_ge_342566866811_coprime_15 h_qpn h_cop15)

/-- Branch `gcd(N, 21) = 1`: `τ(N) ≥ 531441 = 3^12`
    (corollary of `qpn_tau_ge_1240029_coprime_21`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_531441_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) :
    531441 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_1240029_coprime_21 h_qpn h_coprime)

/-- Branch `gcd(N, 105) = 1`: `τ(N) ≥ 22876792454961 = 3^28`
    (since `ω(N) ≥ 28` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_tau_ge_22876792454961_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) :
    22876792454961 ≤ N.divisors.card := by
  have h28 := UALBF.QPN.HagisCohen.qpn_coprime_105_omega_ge_28 h_qpn h_coprime
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne']
  have h_rest : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
    calc 3 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn hp
            omega
  have h_pow : 3 ^ 28 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) h28
  exact le_trans (by decide : 22876792454961 ≤ 3 ^ 28) (le_trans h_pow h_rest)

/-- Branch `gcd(N, 105) = 1`: `τ(N) ≥ 7625597484987 = 3^27`
    (backward-compatible corollary of `qpn_tau_ge_22876792454961_coprime_105`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_7625597484987_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) :
    7625597484987 ≤ N.divisors.card :=
  le_trans (by decide : 7625597484987 ≤ 22876792454961)
    (qpn_tau_ge_22876792454961_coprime_105 h_qpn h_coprime)

/-- Branch `gcd(N, 1155) = 1`: `τ(N) ≥ 109418989131512359209 = 3^42`
    (since `ω(N) ≥ 42` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_tau_ge_109418989131512359209_coprime_1155 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 1155 = 1) :
    109418989131512359209 ≤ N.divisors.card := by
  have h42 := UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42 h_qpn h_coprime
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne']
  have h_rest : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
    calc 3 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn hp
            omega
  have h_pow : 3 ^ 42 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) h42
  exact le_trans (by decide : 109418989131512359209 ≤ 3 ^ 42) (le_trans h_pow h_rest)

/-- Branch `gcd(N, 15015) = 1`: `τ(N) ≥ 381520424476945831628649898809 = 3^62`
    (since `ω(N) ≥ 62` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_tau_ge_381520424476945831628649898809_coprime_15015 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15015 = 1) :
    381520424476945831628649898809 ≤ N.divisors.card := by
  have h62 := qpn_coprime_15015_omega_bound h_qpn h_coprime
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne']
  have h_rest : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
    calc 3 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn hp
            omega
  have h_pow : 3 ^ 62 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) h62
  exact le_trans (by decide : 381520424476945831628649898809 ≤ 3 ^ 62) (le_trans h_pow h_rest)

end UALBF.QPN.MultiplicityBounds
