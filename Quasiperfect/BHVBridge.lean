import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.BHV.CyclotomicFactor
import NumberTheory.BHV.Lucas
import NumberTheory.BHV.SplitReal
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction

/-!
# QPN Bridge: Split-Real BHV Primitive Divisors, Divisor-Count Floors, and Valuation Bounds

Layer 2 theorems connecting the unconditional Layer 1 split-real BHV / Zsigmondy modules
(`NumberTheory.BHV.Lucas`, `NumberTheory.BHV.SplitReal`, `NumberTheory.BHV.CyclotomicFactor`)
to prime-power components `p ^ v_p(N)` of every quasiperfect number `N`:

- `qpn_sigma_prime_pow_exists_primitive_cattaneo_prime`:
  produces a primitive Cattaneo prime `q ∣ σ(p ^ v)` with `q ∣ 2 * N + 1`, `q % (v + 1) = 1`,
  `q % 8 ∈ {1, 3}`, and `¬ (q ∣ p ^ k - 1)` for `0 < k < v + 1`.
- `qpn_sigma_prime_pow_omega_ge_tau_sub_one` & `qpn_two_mul_add_one_omega_ge_tau_sub_one`:
  assigns pairwise distinct primitive prime divisors to every divisor `d > 1` of `v + 1`,
  giving `τ(v + 1) - 1 ≤ ω(σ(p ^ v)) ≤ ω(2 * N + 1)`.
- `qpn_largestPrimeFactor_sigma_ge_two_mul_add_three` &
  `qpn_largestPrimeFactor_sigma_ge_six_mul_add_seven`:
  proves `2 * v + 3 ≤ P^+(2 * N + 1)` universally and the 3x sharpened
  `6 * v + 7 ≤ P^+(2 * N + 1)` whenever `v % 4 = 2`.
- `qpn_val_le_of_sigma_primes_bounded`:
  if every prime `q ∣ σ(p ^ v)` satisfies `q ≤ B`, then `v + 1 < B`.
-/

namespace UALBF.QPN.BHVBridge

open UALBF
open NumberTheory.BHV
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction

private lemma sigma_prime_pow_dvd_sigma {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) :
    sigma (p ^ (N.factorization p)) ∣ sigma N := by
  have hmul : N = p ^ (N.factorization p) * (N / p ^ (N.factorization p)) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd N p)).symm
  have hcop : Nat.Coprime (p ^ (N.factorization p)) (N / p ^ (N.factorization p)) :=
    (Nat.coprime_ordCompl hp hN).pow_left (N.factorization p)
  have hsig : sigma N = sigma (p ^ (N.factorization p)) * sigma (N / p ^ (N.factorization p)) := by
    conv_lhs => rw [hmul]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  exact ⟨sigma (N / p ^ (N.factorization p)), hsig⟩

private lemma qpn_prime_ge_three {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) : 3 ≤ p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hodd : Odd N := (qpn_is_odd_square h_qpn).1
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨c, hc⟩ := h2
    omega
  have := hp_prime.two_le
  omega

private lemma sigma_prime_pow_pos {p e : ℕ} (hp : p.Prime) : 0 < sigma (p ^ e) := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp]
  have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ≤ ∑ i ∈ Finset.range (e + 1), p ^ i :=
    le_trans (by simp) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0)
  omega

/-- Every prime-power component `p ^ v_p(N)` of a quasiperfect number `N` admits a
    primitive Cattaneo prime `q`: `q ∣ σ(p ^ v)`, `q ∣ 2 * N + 1`, `q % (v + 1) = 1`,
    `q % 8 ∈ {1, 3}`, and `¬ (q ∣ p ^ k - 1)` for all `0 < k < v + 1`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_prime_pow_exists_primitive_cattaneo_prime {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    ∃ q : ℕ, q.Prime ∧
      q ∣ sigma (p ^ (N.factorization p)) ∧
      q ∣ 2 * N + 1 ∧
      q % (N.factorization p + 1) = 1 ∧
      (q % 8 = 1 ∨ q % 8 = 3) ∧
      ∀ k : ℕ, 0 < k → k < N.factorization p + 1 → ¬ (q ∣ p ^ k - 1) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge3 : 3 ≤ p := qpn_prime_ge_three h_qpn hp
  obtain ⟨a, ha⟩ := qpn_factorization_even h_qpn p
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have ha1 : 1 ≤ a := by omega
  obtain ⟨q, hprim, hq_mod⟩ :=
    bhv_split_real_primitive_divisor (a := p) (b := 1) (n := 2 * a + 1)
      (by omega) (by omega) (Nat.coprime_one_right p) (by omega) ⟨a, rfl⟩
  have hP_eq : ((p : ℤ) + (1 : ℕ)) = (p : ℤ) + 1 := by norm_cast
  have hQ_eq : ((p : ℤ) * (1 : ℕ)) = (p : ℤ) := by simp
  rcases hprim with ⟨hq_prime, hq_dvd_U, hq_ndvd_D, hq_prim_k⟩
  rw [hP_eq, hQ_eq] at hq_dvd_U hq_ndvd_D hq_prim_k
  have hq_dvd_pp : q ∣ sigma (p ^ (2 * a)) := by
    rw [← sigma_prime_pow_eq_lucasU hp_prime] at hq_dvd_U
    exact Int.ofNat_dvd.mp hq_dvd_U
  rw [← ha] at hq_dvd_pp hq_mod
  have hsig_dvd : sigma (p ^ (N.factorization p)) ∣ sigma N :=
    sigma_prime_pow_dvd_sigma h_qpn.1.ne' hp_prime
  have hq_dvd_sigma : q ∣ sigma N := dvd_trans hq_dvd_pp hsig_dvd
  have hq_dvd_2N1 : q ∣ 2 * N + 1 := by
    rwa [h_qpn.2] at hq_dvd_sigma
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := qpn_sigma_odd h_qpn
    obtain ⟨c, hc⟩ := hq_dvd_sigma
    omega
  have hq_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne2 hq_dvd_sigma
  refine ⟨q, hq_prime, hq_dvd_pp, hq_dvd_2N1, hq_mod, hq_mod8, ?_⟩
  intro k hk_pos hk_lt hq_dvd_pow
  have hq_dvd_Z : (q : ℤ) ∣ ((p ^ k - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hq_dvd_pow
  have h1le : 1 ≤ p ^ k := Nat.one_le_pow k p hp_prime.pos
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one] at hq_dvd_Z
  have hsplit := lucasU_split_eq (p : ℤ) 1 k
  simp only [mul_one, one_pow] at hsplit
  rw [← hsplit] at hq_dvd_Z
  have hq_prime_Z : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
  rcases hq_prime_Z.dvd_or_dvd hq_dvd_Z with hq_sub | hq_Uk
  · apply hq_ndvd_D
    have hD_eq : lucasDisc ((p : ℤ) + 1) (p : ℤ) = ((p : ℤ) - 1) ^ 2 := by
      unfold lucasDisc; ring
    rw [hD_eq]
    exact dvd_trans hq_sub (dvd_pow_self _ (by decide))
  · exact hq_prim_k k hk_pos (by omega) hq_Uk

/-- Multi-divisor primitive prime floor on a single component `σ(p ^ v_p(N))`:
    each divisor `d > 1` of `v_p(N) + 1` contributes a distinct primitive prime divisor
    of `U_d(p + 1, p) ∣ σ(p ^ v_p(N))`, yielding `τ(v_p(N) + 1) - 1 ≤ ω(σ(p ^ v_p(N)))`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_prime_pow_omega_ge_tau_sub_one {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    (N.factorization p + 1).divisors.card - 1 ≤
      (sigma (p ^ (N.factorization p))).primeFactors.card := by
  classical
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge3 : 3 ≤ p := qpn_prime_ge_three h_qpn hp
  obtain ⟨a, ha⟩ := qpn_factorization_even h_qpn p
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  set n := N.factorization p + 1
  have hn_odd : Odd n := ⟨a, by omega⟩
  have hn_pos : 0 < n := by omega
  set D := n.divisors.erase 1
  have hD_card : D.card = n.divisors.card - 1 := by
    rw [Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hn_pos.ne')]
  have hdisc_ne0 : lucasDisc ((p : ℤ) + 1) (p : ℤ) ≠ 0 := by
    unfold lucasDisc
    have hpZ : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge3
    nlinarith
  have hd_ge3 : ∀ d ∈ D, 3 ≤ d := by
    intro d hd
    have ⟨hd_ne1, hd_mem⟩ := Finset.mem_erase.mp hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
    have hd_ne2 : d ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hd_dvd
      obtain ⟨k, hk⟩ := hn_odd
      omega
    omega
  have hex : ∀ d ∈ D,
      ∃ q : ℕ, IsPrimitivePrimeDivisor ((p : ℤ) + 1) (p : ℤ) d q := by
    intro d hd
    have h3 := hd_ge3 d hd
    obtain ⟨q, hprim, _⟩ :=
      zsigmondy_two_base (a := p) (b := 1) (n := d) (by omega) (by omega)
        (Nat.coprime_one_right p) h3 (fun ⟨hp2, _, _⟩ => by omega)
    have hP_eq : ((p : ℤ) + (1 : ℕ)) = (p : ℤ) + 1 := by norm_cast
    have hQ_eq : ((p : ℤ) * (1 : ℕ)) = (p : ℤ) := by simp
    rw [hP_eq, hQ_eq] at hprim
    exact ⟨q, hprim⟩
  let f : ℕ → ℕ := fun d =>
    if hd : d ∈ D then Classical.choose (hex d hd) else 0
  have hf_prim : ∀ d (hd : d ∈ D),
      IsPrimitivePrimeDivisor ((p : ℤ) + 1) (p : ℤ) d (f d) := by
    intro d hd
    simp only [f, dif_pos hd]
    exact Classical.choose_spec (hex d hd)
  have hf_maps : Set.MapsTo f (D : Set ℕ) ((sigma (p ^ (N.factorization p))).primeFactors : Set ℕ) := by
    intro d hd
    have hprim := hf_prim d hd
    have hd_mem := (Finset.mem_erase.mp hd).2
    have hd_dvd_n : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hsub : d.divisors.erase 1 ⊆ n.divisors.erase 1 :=
      Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd hn_pos.ne' hd_dvd_n)
    have hUd_dvd_Un : lucasU ((p : ℤ) + 1) (p : ℤ) d ∣ lucasU ((p : ℤ) + 1) (p : ℤ) n := by
      rw [← prod_lucasCyclotomic_eq_lucasU hdisc_ne0 hd_pos,
          ← prod_lucasCyclotomic_eq_lucasU hdisc_ne0 hn_pos]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hq_dvd_Un : (f d : ℤ) ∣ lucasU ((p : ℤ) + 1) (p : ℤ) n :=
      dvd_trans hprim.2.1 hUd_dvd_Un
    have hUn_eq : lucasU ((p : ℤ) + 1) (p : ℤ) n = (sigma (p ^ (N.factorization p)) : ℤ) := by
      have hn_eq : n = 2 * a + 1 := by omega
      rw [hn_eq, ha, sigma_prime_pow_eq_lucasU hp_prime]
    rw [hUn_eq] at hq_dvd_Un
    have hq_dvd_sig : f d ∣ sigma (p ^ (N.factorization p)) := Int.ofNat_dvd.mp hq_dvd_Un
    exact Nat.mem_primeFactors.mpr ⟨hprim.1, hq_dvd_sig, (sigma_prime_pow_pos hp_prime).ne'⟩
  have hf_inj : Set.InjOn f (D : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hprim₁ := hf_prim d₁ hd₁
      have hprim₂ := hf_prim d₂ hd₂
      have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd₁).2
      rw [← heq] at hprim₂
      exact hprim₂.2.2.2 d₁ hd₁_pos hlt hprim₁.2.1
    · have hprim₁ := hf_prim d₁ hd₁
      have hprim₂ := hf_prim d₂ hd₂
      have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd₂).2
      rw [heq] at hprim₁
      exact hprim₁.2.2.2 d₂ hd₂_pos hgt hprim₂.2.1
  rw [← hD_card]
  exact Finset.card_le_card_of_injOn f hf_maps hf_inj

/-- Multi-divisor primitive prime floor lifted to `2 * N + 1`:
    for any prime factor `p` of a quasiperfect number `N`,
    `τ(v_p(N) + 1) - 1 ≤ ω(2 * N + 1)`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_omega_ge_tau_sub_one {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    (N.factorization p + 1).divisors.card - 1 ≤ (2 * N + 1).primeFactors.card := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hsig_dvd : sigma (p ^ (N.factorization p)) ∣ 2 * N + 1 := by
    rw [← h_qpn.2]
    exact sigma_prime_pow_dvd_sigma h_qpn.1.ne' hp_prime
  have hsub : (sigma (p ^ (N.factorization p))).primeFactors ⊆ (2 * N + 1).primeFactors :=
    Nat.primeFactors_mono hsig_dvd (by omega)
  exact le_trans (qpn_sigma_prime_pow_omega_ge_tau_sub_one h_qpn hp) (Finset.card_le_card hsub)

/-- Universal linear valuation floor on `P^+(2 * N + 1)` via split-real BHV:
    for any prime `p ∈ N.primeFactors`, `2 * v_p(N) + 3 ≤ P^+(2 * N + 1)`. -/
@[ualbf_core_theorem]
theorem qpn_largestPrimeFactor_sigma_ge_two_mul_add_three {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    2 * N.factorization p + 3 ≤ (2 * N + 1).primeFactors.sup id := by
  obtain ⟨q, hq_prime, _, hq_dvd, hq_mod, hq_mod8, _⟩ :=
    qpn_sigma_prime_pow_exists_primitive_cattaneo_prime h_qpn hp
  obtain ⟨a, ha⟩ := qpn_factorization_even h_qpn p
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hdiv := Nat.div_add_mod q (N.factorization p + 1)
  rw [hq_mod] at hdiv
  set k := q / (N.factorization p + 1)
  have hk_ge2 : 2 ≤ k := by
    rcases k with _ | _ | k'
    · simp at hdiv; omega
    · simp at hdiv; omega
    · omega
  have hq_ge : 2 * N.factorization p + 3 ≤ q := by
    have hmul : (N.factorization p + 1) * 2 ≤ (N.factorization p + 1) * k :=
      Nat.mul_le_mul_left _ hk_ge2
    omega
  have hq_mem : q ∈ (2 * N + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩
  exact le_trans hq_ge (Finset.le_sup (f := id) hq_mem)

/-- 3x sharpened valuation floor on `P^+(2 * N + 1)` when `v_p(N) ≡ 2 (mod 4)`:
    combining `q ≡ 1 (mod v_p(N) + 1)` with Cattaneo's `q ≡ 1 or 3 (mod 8)` rules out
    `2 * (v + 1) + 1 ≡ 7 (mod 8)` and `4 * (v + 1) + 1 ≡ 5 (mod 8)`, forcing
    `6 * v_p(N) + 7 ≤ P^+(2 * N + 1)`. -/
@[ualbf_core_theorem]
theorem qpn_largestPrimeFactor_sigma_ge_six_mul_add_seven {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hv_mod4 : N.factorization p % 4 = 2) :
    6 * N.factorization p + 7 ≤ (2 * N + 1).primeFactors.sup id := by
  obtain ⟨q, hq_prime, _, hq_dvd, hq_mod, hq_mod8, _⟩ :=
    qpn_sigma_prime_pow_exists_primitive_cattaneo_prime h_qpn hp
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  set n := N.factorization p + 1
  have hn_mod4 : n % 4 = 3 := by omega
  have hdiv := Nat.div_add_mod q n
  rw [hq_mod] at hdiv
  set k := q / n
  have hk_ge6 : 6 ≤ k := by
    rcases k with _ | _ | _ | _ | _ | _ | k'
    · simp at hdiv; omega
    · simp at hdiv; omega
    · have : q = 2 * n + 1 := by omega
      omega
    · have : q = 3 * n + 1 := by omega
      omega
    · have : q = 4 * n + 1 := by omega
      omega
    · have : q = 5 * n + 1 := by omega
      omega
    · omega
  have hq_ge : 6 * N.factorization p + 7 ≤ q := by
    have hmul : n * 6 ≤ n * k := Nat.mul_le_mul_left n hk_ge6
    omega
  have hq_mem : q ∈ (2 * N + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩
  exact le_trans hq_ge (Finset.le_sup (f := id) hq_mem)

/-- Bounded-primes valuation tail bound: if every prime factor `q ∣ σ(p ^ v_p(N))`
    satisfies `q ≤ B`, then `v_p(N) + 1 < B`. -/
@[ualbf_core_theorem]
theorem qpn_val_le_of_sigma_primes_bounded {N p B : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hbound : ∀ q : ℕ, q.Prime → q ∣ sigma (p ^ (N.factorization p)) → q ≤ B) :
    N.factorization p + 1 < B := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge3 : 3 ≤ p := qpn_prime_ge_three h_qpn hp
  obtain ⟨a, ha⟩ := qpn_factorization_even h_qpn p
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  rw [ha] at hbound ⊢
  refine bhv_split_real_bounded_primes_tail_bound (a := p) (b := 1) (n := 2 * a + 1) (B := B)
    (by omega) (by omega) (Nat.coprime_one_right p) (by omega) ⟨a, rfl⟩ ?_
  intro q hq_prime hq_dvd_U
  have hP_eq : ((p : ℤ) + (1 : ℕ)) = (p : ℤ) + 1 := by norm_cast
  have hQ_eq : ((p : ℤ) * (1 : ℕ)) = (p : ℤ) := by simp
  rw [hP_eq, hQ_eq, ← sigma_prime_pow_eq_lucasU hp_prime] at hq_dvd_U
  exact hbound q hq_prime (Int.ofNat_dvd.mp hq_dvd_U)

end UALBF.QPN.BHVBridge
