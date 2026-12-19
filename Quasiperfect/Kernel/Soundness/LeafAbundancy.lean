import Quasiperfect.PrasadSunitha
import Quasiperfect.AbundancyBound
import Quasiperfect.ComponentBounds
import Quasiperfect.Kernel.Soundness.Context
/-!
# Certificate Soundness: Abundancy, Structural & Terminal Leaf Refutation Rules

Asymptotic abundancy tail-bound and 1-to-2-prime terminal helper lemmas, plus
individual soundness lemmas for `prasadSunitha`, `eulerCeiling`,
`coprime3Omega8`, `div3Omega7`, `abundancyOverflow`, `abundancyStarvation`,
`abundancyTailBound`, `lastPrimeDiscriminant`, `singlePrimeQuadratic`, and
`twoPrimeTerminal`.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.AbundancyBound
open UALBF.QPN.ComponentBounds

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

/-! ## Asymptotic Abundancy Tail Bound & 1-to-2-Prime Terminal Lemmas -/

lemma nextOdd_odd (n : Nat) : nextOdd n % 2 = 1 := by
  unfold nextOdd
  rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq]
  split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega

lemma nextOdd_ge (n : Nat) : n ≤ nextOdd n := by
  unfold nextOdd
  rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq]
  split <;> omega

lemma nextOdd_le_of_odd {n q : Nat} (hq_odd : q % 2 = 1) (hle : n ≤ q) :
    nextOdd n ≤ q := by
  unfold nextOdd
  rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq]
  split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega

private lemma list_sort_prod_eq_finset_prod (s : Finset Nat) (f : Nat → Nat) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ q ∈ s, f q := by
  change ((↑(s.sort (· ≤ ·)) : Multiset Nat).map f).prod = (s.val.map f).prod
  rw [Finset.sort_eq]

private lemma sigma_prime_pow_mul_pred_lt {p : Nat} (hp : p.Prime) (k : Nat) :
    sigma (p ^ k) * (p - 1) < p * p ^ k := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : sigma (p ^ k) = ∑ x ∈ Finset.range (k + 1), p ^ x := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  rw [hsum]
  have hgeom : (∑ x ∈ Finset.range (k + 1), p ^ x) * (p - 1) + 1 = p ^ (k + 1) := by
    clear hsum
    induction k with
    | zero =>
      simp
      omega
    | succ k' ih =>
      rw [Finset.sum_range_succ, Nat.add_mul]
      have hp_sub : p ^ (k' + 1) * (p - 1) + p ^ (k' + 1) = p ^ (k' + 1) * p := by
        calc p ^ (k' + 1) * (p - 1) + p ^ (k' + 1)
            = p ^ (k' + 1) * ((p - 1) + 1) := by ring
          _ = p ^ (k' + 1) * p := by rw [Nat.sub_add_cancel (by omega)]
      calc (∑ x ∈ Finset.range (k' + 1), p ^ x) * (p - 1) + p ^ (k' + 1) * (p - 1) + 1
          = ((∑ x ∈ Finset.range (k' + 1), p ^ x) * (p - 1) + 1) + p ^ (k' + 1) * (p - 1) := by ring
        _ = p ^ (k' + 1) + p ^ (k' + 1) * (p - 1) := by rw [ih]
        _ = p ^ (k' + 1) * (p - 1) + p ^ (k' + 1) := by ring
        _ = p ^ (k' + 1) * p := hp_sub
        _ = p ^ (k' + 1 + 1) := (pow_succ p (k' + 1)).symm
  rw [pow_succ, Nat.mul_comm (p ^ k) p] at hgeom
  omega

private lemma sigma_prime_pow_mul_pred_le {p : Nat} (hp : p.Prime) (k : Nat) :
    sigma (p ^ k) * (p - 1) ≤ p * p ^ k :=
  Nat.le_of_lt (sigma_prime_pow_mul_pred_lt hp k)

private lemma higherDivNum_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => Nat.mul acc pk.1) init = init * higherDivNum hs := by
  unfold higherDivNum
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.mul init pk.1), ih (Nat.mul 1 pk.1),
      nat_mul_eq, nat_mul_eq, Nat.one_mul, Nat.mul_assoc]

private lemma higherDivNum_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivNum ((p, k) :: rest) = p * higherDivNum rest := by
  unfold higherDivNum
  simp only [List.foldl_cons, nat_mul_eq, Nat.one_mul]
  exact higherDivNum_foldl_mul rest p

private lemma higherDivDen_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => Nat.mul acc (Nat.sub pk.1 1)) init = init * higherDivDen hs := by
  unfold higherDivDen
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.mul init (Nat.sub pk.1 1)), ih (Nat.mul 1 (Nat.sub pk.1 1)),
      nat_mul_eq, nat_mul_eq, nat_sub_eq, Nat.one_mul, Nat.mul_assoc]

private lemma higherDivDen_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivDen ((p, k) :: rest) = (p - 1) * higherDivDen rest := by
  unfold higherDivDen
  simp only [List.foldl_cons, nat_mul_eq, nat_sub_eq, Nat.one_mul]
  exact higherDivDen_foldl_mul rest (p - 1)

private lemma higherDivDen_pos (hs : List (Nat × Nat))
    (hvalid : ∀ p k, (p, k) ∈ hs → p.Prime) :
    0 < higherDivDen hs := by
  induction hs with
  | nil => unfold higherDivDen; decide
  | cons pk rest ih =>
    rw [higherDivDen_cons]
    have hp := hvalid pk.1 pk.2 (List.mem_cons_self ..)
    have hp2 := hp.two_le
    exact Nat.mul_pos (by omega) (ih (fun p k hm => hvalid p k (List.mem_cons_of_mem _ hm)))

private lemma oddTailDen_pos (m k : Nat) (hm : 3 ≤ m) : 0 < oddTailDen m k := by
  induction k with
  | zero => unfold oddTailDen; decide
  | succ k' ih =>
    unfold oddTailDen
    simp only [nat_mul_eq, nat_sub_eq, nat_add_eq]
    exact Nat.mul_pos ih (by omega)

private lemma oddSqProd_pos (m k : Nat) (hm : 3 ≤ m) : 0 < oddSqProd m k := by
  induction k with
  | zero => unfold oddSqProd; decide
  | succ k' ih =>
    unfold oddSqProd
    simp only [nat_mul_eq, nat_add_eq]
    exact Nat.mul_pos ih (Nat.mul_pos (by omega) (by omega))

private lemma oddSqProd_mono {m k1 k2 : Nat} (hm : 3 ≤ m) (hle : k1 ≤ k2) :
    oddSqProd m k1 ≤ oddSqProd m k2 := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k' _ ih =>
    have hge1 : 1 ≤ (m + 2 * k') * (m + 2 * k') := by nlinarith
    calc oddSqProd m k1 ≤ oddSqProd m k' := ih
      _ = oddSqProd m k' * 1 := (Nat.mul_one _).symm
      _ ≤ oddSqProd m k' * ((m + 2 * k') * (m + 2 * k')) := Nat.mul_le_mul_left _ hge1
      _ = oddSqProd m (k' + 1) := rfl

private lemma oddTail_ratio_mono {m k1 k2 : Nat} (hm : 3 ≤ m) (hle : k1 ≤ k2) :
    oddTailNum m k1 * oddTailDen m k2 ≤ oddTailDen m k1 * oddTailNum m k2 := by
  induction hle with
  | refl =>
    rw [Nat.mul_comm]
  | @step k' _ ih =>
    have hstep : m + 2 * k' - 1 ≤ m + 2 * k' := by omega
    calc oddTailNum m k1 * oddTailDen m (k' + 1)
        = (oddTailNum m k1 * oddTailDen m k') * (m + 2 * k' - 1) := by
            change oddTailNum m k1 * (oddTailDen m k' * (m + 2 * k' - 1)) = _
            ring
      _ ≤ (oddTailDen m k1 * oddTailNum m k') * (m + 2 * k') :=
          Nat.mul_le_mul ih hstep
      _ = oddTailDen m k1 * oddTailNum m (k' + 1) := by
          change _ = oddTailDen m k1 * (oddTailNum m k' * (m + 2 * k'))
          ring

private lemma ratio_antitone {a b : Nat} (hb : 2 ≤ b) (hab : b ≤ a) :
    a * (b - 1) ≤ (a - 1) * b := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

private lemma sigma_mul_primeFactors_le (M : Nat) (hM : 0 < M) :
    sigma M * (∏ q ∈ M.primeFactors, (q - 1)) ≤ M * (∏ q ∈ M.primeFactors, q) := by
  induction hcard : M.primeFactors.card generalizing M with
  | zero =>
    have hM1 : M = 1 := by
      by_contra hne
      have hgt1 : 1 < M := by omega
      rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt1) with ⟨p, hp, hdvd⟩
      have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.ne_of_gt hM⟩
      have hpos : 0 < M.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hM1
    simp [sigma]
  | succ n ih =>
    have hne : M.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨p, hp_mem⟩
    have hp_info := Nat.mem_primeFactors.mp hp_mem
    rcases hp_info with ⟨hp_prime, hp_dvd, hM_ne0⟩
    set a := M.factorization p
    have ha_pos : 0 < a := hp_prime.factorization_pos_of_dvd hM_ne0 hp_dvd
    have hpa_dvd : p ^ a ∣ M := Nat.ordProj_dvd M p
    set M' := M / p ^ a
    have hpa_pos : 0 < p ^ a := pow_pos hp_prime.pos a
    have hM_eq : M = p ^ a * M' := (Nat.mul_div_cancel' hpa_dvd).symm
    have hM'_pos : 0 < M' := by
      by_contra h0
      have h0' : M' = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.mul_zero] at hM_eq
      omega
    have hp_not_dvd_M' : ¬ (p ∣ M') := by
      intro hdvd'
      rcases hdvd' with ⟨r, hr⟩
      have hpa1 : p ^ (a + 1) ∣ M := ⟨r, by rw [hM_eq, hr, pow_succ]; ring⟩
      have hle := (hp_prime.pow_dvd_iff_le_factorization hM_ne0).mp hpa1
      omega
    have hcop : (p ^ a).Coprime M' :=
      Nat.Coprime.pow_left a (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_M')
    have hpf_eq : M.primeFactors = insert p M'.primeFactors := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hqdvd, _⟩
        rw [hM_eq] at hqdvd
        rcases hq.dvd_mul.mp hqdvd with h1 | h2
        · left
          exact (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow h1)
        · right
          exact ⟨hq, h2, Nat.ne_of_gt hM'_pos⟩
      · rintro (rfl | ⟨hq, hqdvd, _⟩)
        · exact ⟨hp_prime, hp_dvd, hM_ne0⟩
        · exact ⟨hq, by rw [hM_eq]; exact dvd_mul_of_dvd_right hqdvd _, hM_ne0⟩
    have hp_not_mem : p ∉ M'.primeFactors := by
      intro hm
      exact hp_not_dvd_M' (Nat.mem_primeFactors.mp hm).2.1
    have hcard' : M'.primeFactors.card = n := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_mem] at hcard
      omega
    have hih := ih M' hM'_pos hcard'
    have hsigma_mul : sigma M = sigma (p ^ a) * sigma M' := by
      conv_lhs => rw [hM_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hcop
    have hprod_den : ∏ q ∈ M.primeFactors, (q - 1) =
        (p - 1) * ∏ q ∈ M'.primeFactors, (q - 1) := by
      rw [hpf_eq, Finset.prod_insert hp_not_mem]
    have hprod_num : ∏ q ∈ M.primeFactors, q =
        p * ∏ q ∈ M'.primeFactors, q := by
      rw [hpf_eq, Finset.prod_insert hp_not_mem]
    rw [hsigma_mul, hprod_den, hprod_num]
    have h1 := sigma_prime_pow_mul_pred_le hp_prime a
    calc sigma (p ^ a) * sigma M' * ((p - 1) * ∏ q ∈ M'.primeFactors, (q - 1))
        = (sigma (p ^ a) * (p - 1)) * (sigma M' * ∏ q ∈ M'.primeFactors, (q - 1)) := by ring
      _ ≤ (p * p ^ a) * (M' * ∏ q ∈ M'.primeFactors, q) := Nat.mul_le_mul h1 hih
      _ = (p ^ a * M') * (p * ∏ q ∈ M'.primeFactors, q) := by ring
      _ = M * (p * ∏ q ∈ M'.primeFactors, q) := by rw [← hM_eq]

private lemma odd_sorted_list_ge (L : List Nat) (m : Nat)
    (hm_odd : m % 2 = 1)
    (hsorted : L.Pairwise (· < ·))
    (hall_ge : ∀ q ∈ L, m ≤ q)
    (hall_odd : ∀ q ∈ L, q % 2 = 1) :
    oddSqProd m L.length ≤ (L.map (fun q => q * q)).prod ∧
    L.prod * oddTailDen m L.length ≤ (L.map (fun q => q - 1)).prod * oddTailNum m L.length := by
  induction L generalizing m with
  | nil =>
    simp [oddSqProd, oddTailDen, oddTailNum]
  | cons q rest ih =>
    rw [List.pairwise_cons] at hsorted
    have hq_ge : m ≤ q := hall_ge q (List.mem_cons_self ..)
    have hq_odd : q % 2 = 1 := hall_odd q (List.mem_cons_self ..)
    have hrest_ge : ∀ r ∈ rest, m + 2 ≤ r := by
      intro r hr
      have hqr : q < r := hsorted.1 r hr
      have hr_odd : r % 2 = 1 := hall_odd r (List.mem_cons_of_mem _ hr)
      omega
    have hrest_odd : ∀ r ∈ rest, r % 2 = 1 :=
      fun r hr => hall_odd r (List.mem_cons_of_mem _ hr)
    have hih := ih (m + 2) (by omega) hsorted.2 hrest_ge hrest_odd
    have hsq_shift : ∀ k, oddSqProd m (k + 1) = (m * m) * oddSqProd (m + 2) k := by
      intro k
      induction k with
      | zero => simp [oddSqProd]
      | succ k' ihk =>
        change oddSqProd m (k' + 1) * ((m + 2 * (k' + 1)) * (m + 2 * (k' + 1))) =
          m * m * (oddSqProd (m + 2) k' * ((m + 2 + 2 * k') * (m + 2 + 2 * k')))
        rw [ihk]
        have h1 : m + 2 * (k' + 1) = m + 2 + 2 * k' := by omega
        rw [h1]
        ring
    have hnum_shift : ∀ k, oddTailNum m (k + 1) = m * oddTailNum (m + 2) k := by
      intro k
      induction k with
      | zero => simp [oddTailNum]
      | succ k' ihk =>
        change oddTailNum m (k' + 1) * (m + 2 * (k' + 1)) =
          m * (oddTailNum (m + 2) k' * (m + 2 + 2 * k'))
        rw [ihk]
        have h1 : m + 2 * (k' + 1) = m + 2 + 2 * k' := by omega
        rw [h1]
        ring
    have hden_shift : ∀ k, oddTailDen m (k + 1) = (m - 1) * oddTailDen (m + 2) k := by
      intro k
      induction k with
      | zero => simp [oddTailDen]
      | succ k' ihk =>
        change oddTailDen m (k' + 1) * (m + 2 * (k' + 1) - 1) =
          (m - 1) * (oddTailDen (m + 2) k' * (m + 2 + 2 * k' - 1))
        rw [ihk]
        have h1 : m + 2 * (k' + 1) - 1 = m + 2 + 2 * k' - 1 := by omega
        rw [h1]
        ring
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [hsq_shift, hnum_shift, hden_shift]
    constructor
    · exact Nat.mul_le_mul (Nat.mul_le_mul hq_ge hq_ge) hih.1
    · have hq_ratio : q * (m - 1) ≤ (q - 1) * m := by
        by_cases hm2 : 2 ≤ m
        · exact ratio_antitone hm2 hq_ge
        · have hm1 : m = 1 := by omega
          subst hm1
          simp
      calc q * rest.prod * ((m - 1) * oddTailDen (m + 2) rest.length)
          = (q * (m - 1)) * (rest.prod * oddTailDen (m + 2) rest.length) := by ring
        _ ≤ ((q - 1) * m) * ((rest.map (fun q => q - 1)).prod * oddTailNum (m + 2) rest.length) :=
            Nat.mul_le_mul hq_ratio hih.2
        _ = (q - 1) * (rest.map (fun q => q - 1)).prod * (m * oddTailNum (m + 2) rest.length) := by ring

private lemma higher_part_decomposition (hs : List (Nat × Nat)) (N : Nat) (hN : 0 < N)
    (hvalid : ∀ p k, (p, k) ∈ hs → p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ N)
    (hnodup : (hs.map Prod.fst).Nodup) :
    ∃ nh, 0 < nh ∧ nh ∣ N ∧ nh.Coprime (N / nh) ∧
      higherDivProd hs ∣ nh ∧
      sigma nh * higherDivDen hs ≤ nh * higherDivNum hs ∧
      (∀ q, q.Prime → (q ∣ nh ↔ q ∈ hs.map Prod.fst)) := by
  induction hs with
  | nil =>
    refine ⟨1, by decide, one_dvd N, Nat.coprime_one_left _, ?_, ?_, ?_⟩
    · unfold higherDivProd; exact one_dvd 1
    · unfold higherDivDen higherDivNum sigma; decide
    · intro q hq
      simp only [List.map_nil, List.not_mem_nil, iff_false]
      exact hq.not_dvd_one
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_notmem, hrest_nodup⟩
    rcases hvalid p k (List.mem_cons_self ..) with ⟨hp_prime, hk1, hpk_dvd⟩
    rcases ih (fun q j hm => hvalid q j (List.mem_cons_of_mem _ hm)) hrest_nodup with
      ⟨nh_r, hnh_r_pos, hnh_r_dvd, hnh_r_cop, hprod_r_dvd, hsigma_r, hprime_r⟩
    set a := N.factorization p
    have hp_dvd_N : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hpk_dvd
    have hka : k ≤ a := (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt hN)).mp hpk_dvd
    have hpa_dvd : p ^ a ∣ N := Nat.ordProj_dvd N p
    have hpa_pos : 0 < p ^ a := pow_pos hp_prime.pos a
    have hp_not_dvd_r : ¬ (p ∣ nh_r) := by
      intro hd
      exact hp_notmem ((hprime_r p hp_prime).mp hd)
    have hcop_pa_r : (p ^ a).Coprime nh_r :=
      Nat.Coprime.pow_left a (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_r)
    have hmul_dvd : p ^ a * nh_r ∣ N :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_pa_r hpa_dvd hnh_r_dvd
    have hmul_pos : 0 < p ^ a * nh_r := Nat.mul_pos hpa_pos hnh_r_pos
    have hmul_cop : (p ^ a * nh_r).Coprime (N / (p ^ a * nh_r)) := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.pow_left
        rw [hp_prime.coprime_iff_not_dvd]
        intro hdvd_q
        rcases hmul_dvd with ⟨m, hm⟩
        have hq_eq : N / (p ^ a * nh_r) = m := by
          rw [hm, Nat.mul_div_cancel_left _ hmul_pos]
        rw [hq_eq] at hdvd_q
        rcases hdvd_q with ⟨r, hr⟩
        have hpa1 : p ^ (a + 1) ∣ N := ⟨nh_r * r, by rw [hm, hr, pow_succ]; ring⟩
        have hle := (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt hN)).mp hpa1
        omega
      · have hdiv_dvd : N / (p ^ a * nh_r) ∣ N / nh_r := by
          rcases hmul_dvd with ⟨m, hm⟩
          have h1 : N / (p ^ a * nh_r) = m := by
            rw [hm, Nat.mul_div_cancel_left _ hmul_pos]
          have h2 : N / nh_r = p ^ a * m := by
            have hm' : N = nh_r * (p ^ a * m) := by rw [hm]; ring
            rw [hm', Nat.mul_div_cancel_left _ hnh_r_pos]
          rw [h1, h2]
          exact dvd_mul_left m (p ^ a)
        exact Nat.Coprime.coprime_dvd_right hdiv_dvd hnh_r_cop
    refine ⟨p ^ a * nh_r, hmul_pos, hmul_dvd, hmul_cop, ?_, ?_, ?_⟩
    · rw [higherDivProd_cons]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hka) hprod_r_dvd
    · rw [higherDivDen_cons, higherDivNum_cons]
      have hsig_mul : sigma (p ^ a * nh_r) = sigma (p ^ a) * sigma nh_r := by
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hcop_pa_r
      rw [hsig_mul]
      have h1 := sigma_prime_pow_mul_pred_le hp_prime a
      calc sigma (p ^ a) * sigma nh_r * ((p - 1) * higherDivDen rest)
          = (sigma (p ^ a) * (p - 1)) * (sigma nh_r * higherDivDen rest) := by ring
        _ ≤ (p * p ^ a) * (nh_r * higherDivNum rest) := Nat.mul_le_mul h1 hsigma_r
        _ = p ^ a * nh_r * (p * higherDivNum rest) := by ring
    · intro q hq
      simp only [List.map_cons, List.mem_cons]
      constructor
      · intro hdvd
        rcases hq.dvd_mul.mp hdvd with h1 | h2
        · left
          exact (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow h1)
        · right
          exact (hprime_r q hq).mp h2
      · rintro (rfl | hm)
        · exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
        · exact dvd_mul_of_dvd_right ((hprime_r q hq).mpr hm) _

private lemma noSinglePrimeSquareSolution_sound {ctx : BranchCtx} {bound m N q : Nat}
    (hcheck : noSinglePrimeSquareSolution ctx bound m = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N)
    (hq_prime : q.Prime) (hq_odd : q % 2 = 1) (hq_ge : m ≤ q)
    (hq_not_pref : ¬ (q ∣ ctx.prefixProd))
    (hNq : N = ctx.prefixProd * (q * q)) :
    False := by
  have hcop : ctx.prefixProd.Coprime (q * q) := by
    have : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_not_pref).symm
    exact Nat.Coprime.mul_right this this
  have hsigma_q2 : sigma (q * q) = q * q + q + 1 := by
    have h1 : q * q = q ^ 2 := by ring
    rw [h1, ← sigmaPrimePow_eq_sigma hq_prime 2]
    simp [sigmaPrimePow]
    ring
  have hsigma_N : sigma N = ctx.sigmaPrefix * (q * q + q + 1) := by
    rw [hNq, hctx.prefix_sigma, ← hsigma_q2]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  have hqpn_eq : ctx.sigmaPrefix * (q * q + q + 1) = 2 * (ctx.prefixProd * (q * q)) + 1 := by
    rw [← hsigma_N, ← hNq]
    exact h_qpn.2
  unfold noSinglePrimeSquareSolution at hcheck
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_blt_eq_decide,
    nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, natSqrt_eq_sqrt] at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i hs_ne0
    have hs_pos : 1 ≤ ctx.sigmaPrefix := by
      simp only [beq_iff_eq] at hs_ne0
      omega
    split at hcheck
    · rename_i hs_ge
      simp only [decide_eq_true_eq] at hs_ge
      have hq_pos : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
      have hpref_pos : 1 ≤ ctx.prefixProd := hctx.prefix_pos
      nlinarith
    · rename_i hs_lt
      simp only [decide_eq_true_eq, not_le] at hs_lt
      have hA_pos : 0 < 2 * ctx.prefixProd - ctx.sigmaPrefix := by omega
      set a := 2 * ctx.prefixProd - ctx.sigmaPrefix
      set s := ctx.sigmaPrefix
      set disc := s * s + 4 * a * (s - 1)
      have ha_eq : a * (q * q) = s * q + (s - 1) := by
        have h1 : a + s = 2 * ctx.prefixProd := by omega
        zify [hs_pos] at h1 hqpn_eq ⊢
        nlinarith
      have h2aq_ge_s : s ≤ 2 * a * q := by
        have hq1 : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
        nlinarith
      have hsq : (2 * a * q - s) * (2 * a * q - s) = disc := by
        dsimp only [disc]
        zify [h2aq_ge_s, hs_pos] at ha_eq ⊢
        nlinarith
      have hsqrt_eq : Nat.sqrt disc = 2 * a * q - s := by
        rw [← hsq, Nat.sqrt_eq]
      have hrr : (!(Nat.sqrt disc * Nat.sqrt disc == disc)) = false := by
        simp [hsqrt_eq, hsq]
      have hsr_eq : s + Nat.sqrt disc = 2 * a * q := by
        rw [hsqrt_eq]
        omega
      have hmod0 : (!((s + Nat.sqrt disc) % (2 * a) == 0)) = false := by
        rw [hsr_eq]
        have : (2 * a * q) % (2 * a) = 0 := Nat.mul_mod_right (2 * a) q
        simp [this]
      have hq_div : (s + Nat.sqrt disc) / (2 * a) = q := by
        rw [hsr_eq]
        exact Nat.mul_div_cancel_left q (by omega)
      change (if (!(Nat.sqrt disc * Nat.sqrt disc == disc)) = true then true
        else if (!((s + Nat.sqrt disc) % (2 * a) == 0)) = true then true
        else decide ((s + Nat.sqrt disc) / (2 * a) < m) ||
          decide (bound < ctx.prefixProd * (((s + Nat.sqrt disc) / (2 * a)) * ((s + Nat.sqrt disc) / (2 * a)))) ||
          !(isPrimeBool ((s + Nat.sqrt disc) / (2 * a)) && ((s + Nat.sqrt disc) / (2 * a)) % 2 == 1) ||
          ctx.hasExactPrime ((s + Nat.sqrt disc) / (2 * a)) ||
          ctx.excluded.any (fun p => p == ((s + Nat.sqrt disc) / (2 * a)))) = true at hcheck
      rw [hrr, hmod0, hq_div] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff] at hcheck
      have hq_not_exact : ctx.hasExactPrime q = false := by
        cases h : ctx.hasExactPrime q
        · rfl
        · exfalso
          unfold BranchCtx.hasExactPrime at h
          rw [List.any_eq_true] at h
          rcases h with ⟨⟨q', e'⟩, hm, heq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at heq
          subst heq
          exact hq_not_pref ((hctx.prefix_prime_dvd q' hq_prime).mpr ⟨e', hm⟩)
      have hq_not_excl : ctx.excluded.any (fun p => p == q) = false := by
        cases h : ctx.excluded.any (fun p => p == q)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨p, hm, heq⟩
          simp only [beq_iff_eq] at heq
          subst heq
          exact hctx.excluded_not_dvd p hm (by rw [hNq]; exact dvd_mul_of_dvd_right (dvd_mul_left p p) _)
      have hq_prime_b : isPrimeBool q = true := isPrimeBool_complete hq_prime
      have hq_odd_b : (q % 2 == 1) = true := by simp [hq_odd]
      rcases hcheck with (((h1 | h2) | (h3 | h4)) | h5) | h6
      · omega
      · rw [← hNq] at h2; omega
      · rw [hq_prime_b] at h3; exact Bool.noConfusion h3
      · rw [hq_odd_b] at h4; exact Bool.noConfusion h4
      · rw [hq_not_exact] at h5; exact Bool.noConfusion h5
      · rw [hq_not_excl] at h6; exact Bool.noConfusion h6

private lemma checkTwoPrimeLoop_at {ctx : BranchCtx} {bound pStart pMax fuel p : Nat}
    (hloop : checkTwoPrimeLoop ctx bound pStart pMax fuel = true)
    (hp_ge : pStart ≤ p) (hp_le : p ≤ pMax)
    (hpar : p % 2 = pStart % 2)
    (hfuel : p < pStart + 2 * fuel)
    (hp_prime : isPrimeBool p = true) (hp_odd : p % 2 = 1)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    noSinglePrimeSquareSolution (ctx.withExact p 1) bound (p + 2) = true ∧
    (ctx.prefixProd * (p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 4 ≠ 2 * (ctx.prefixProd * (p * p * p * p)) + 1) := by
  induction fuel generalizing pStart with
  | zero => omega
  | succ fuel' ih =>
    unfold checkTwoPrimeLoop at hloop
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq,
      nat_mul_eq] at hloop
    split at hloop
    · rename_i hgt; simp only [decide_eq_true_eq] at hgt; omega
    · simp only [Bool.and_eq_true] at hloop
      by_cases heq : p = pStart
      · subst heq
        have hthis := hloop.1
        split at hthis
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hthis
          refine ⟨hthis.1, ?_⟩
          rcases hthis.2 with h1 | h2
          · left; have : p * p * (p * p) = p * p * p * p := by ring
            rw [this] at h1; exact h1
          · right; have : p * p * (p * p) = p * p * p * p := by ring
            rw [this] at h2; exact h2
        · rename_i hneg
          exfalso
          exact hneg (by simp [hp_prime, hp_odd, hp_not_exact, hp_not_excl])
      · exact ih hloop.2 (by omega) (by omega) (by omega)

lemma allUnassignedPrimesPresentLoop_at {ps : List Nat} {ctx : BranchCtx}
    {pStart pMax fuel p : Nat}
    (hloop : allUnassignedPrimesPresentLoop ps ctx pStart pMax fuel = true)
    (hp_ge : pStart ≤ p) (hp_le : p ≤ pMax)
    (hpar : p % 2 = pStart % 2)
    (hfuel : p < pStart + 2 * fuel)
    (hp_prime : isPrimeBool p = true) (hp_odd : p % 2 = 1)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    p ∈ ps := by
  induction fuel generalizing pStart with
  | zero => omega
  | succ fuel' ih =>
    unfold allUnassignedPrimesPresentLoop at hloop
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq] at hloop
    split at hloop
    · rename_i hgt; simp only [decide_eq_true_eq] at hgt; omega
    · simp only [Bool.and_eq_true] at hloop
      by_cases heq : p = pStart
      · subst heq
        have hthis := hloop.1
        split at hthis
        · simp only [List.any_eq_true, beq_iff_eq] at hthis
          rcases hthis with ⟨p', hmem, rfl⟩
          exact hmem
        · rename_i hneg
          exfalso
          exact hneg (by simp [hp_prime, hp_odd, hp_not_exact, hp_not_excl])
      · exact ih hloop.2 (by omega) (by omega) (by omega)

/-- Soundness of the `prasadSunitha` leaf rule. -/
theorem checkLeaf_prasadSunitha_sound {primeLimit : Nat} {components : List Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.prasadSunitha primeLimit components) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
    Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨⟨hex3, hex5⟩, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
  have hnot3 : ¬ (3 ∣ N) := by
    rw [List.any_eq_true] at hex3
    rcases hex3 with ⟨p, hpmem, hp3⟩
    simp only [beq_iff_eq] at hp3
    subst hp3
    exact hctx.excluded_not_dvd 3 hpmem
  have hnot5 : ¬ (5 ∣ N) := by
    rw [List.any_eq_true] at hex5
    rcases hex5 with ⟨p, hpmem, hp5⟩
    simp only [beq_iff_eq] at hp5
    subst hp5
    exact hctx.excluded_not_dvd 5 hpmem
  have hcop15 : N.gcd 15 = 1 := by
    have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
    have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
    have h15 : Nat.Coprime 15 N := Nat.Coprime.mul_left hcop3 hcop5
    exact h15.symm.gcd_eq_one
  have hsub : N.primeFactors ⊆ components.toFinset := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, _⟩
    rw [List.mem_toFinset]
    by_cases hq_pref : q ∣ ctx.prefixProd
    · rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he⟩
      rw [List.all_eq_true] at hex_in
      have hmem_c := hex_in (q, e) he
      rw [List.any_eq_true] at hmem_c
      rcases hmem_c with ⟨c, hcmem, hcq⟩
      simp only [beq_iff_eq] at hcq
      subst hcq
      exact hcmem
    · have hq_odd : q % 2 = 1 := by
        rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
        have hq_ne2 : q ≠ 2 := by
          intro h2
          subst h2
          rcases hodd with ⟨k, hk⟩
          rcases hq_dvd with ⟨j, hj⟩
          omega
        rcases hq_prime.eq_two_or_odd with h2 | h1
        · exact absurd h2 hq_ne2
        · exact h1
      have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
        cases h : ctx.excluded.any (fun p => p == q)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨p, hpmem, hpq⟩
          simp only [beq_iff_eq] at hpq
          subst hpq
          exact hctx.excluded_not_dvd p hpmem hq_dvd
      have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
        rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
        have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
        have hq2_dvd_N : q ^ 2 ∣ N := by
          rcases hq_dvd_m with ⟨r, hr⟩
          exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
        have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
          Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        rw [hN_eq] at hq2_dvd_N
        exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
      have hNR_pos : 0 < N / ctx.prefixProd := by
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hpos := h_qpn.1
        rw [hN_eq] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
        have h1 : q * q ≤ N / ctx.prefixProd := by
          have := Nat.le_of_dvd hNR_pos hq_sq_dvd
          simpa [sq] using this
        have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd :=
          Nat.div_le_div_right hN_le
        omega
      have hq_le_lim : q ≤ primeLimit := by
        by_contra hgt
        have h1 : primeLimit + 1 ≤ q := by omega
        have h2 : (primeLimit + 1) * (primeLimit + 1) ≤ q * q := Nat.mul_le_mul h1 h1
        omega
      unfold allUnexcludedOddPrimesIn at hall_odd
      rw [List.all_eq_true] at hall_odd
      have hmem_c := hall_odd q (List.mem_range.mpr (by rw [nat_add_eq]; omega))
      simp only [cond_eq_ite, nat_mod_eq, nat_beq_eq_beq, isPrimeBool_complete hq_prime,
        hq_odd, beq_self_eq_true, hq_not_ex, Bool.not_false, Bool.and_self, ↓reduceIte,
        List.any_eq_true, beq_iff_eq] at hmem_c
      rcases hmem_c with ⟨c, hcmem, rfl⟩
      exact hcmem
  have hps := prasad_sunitha_component_bound_qpn h_qpn hcop15 hsub
  have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
  omega


/-- Soundness of the `eulerCeiling` leaf rule. -/
theorem checkLeaf_eulerCeiling_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .eulerCeiling ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hleaf
  have hN_gt1 : N > 1 := by
    by_contra hle
    have hp_cases : N = 0 ∨ N = 1 := by omega
    rcases hp_cases with rfl | rfl
    · have h_eq : sigma 0 = 2 * 0 + 1 := h_qpn.2; revert h_eq; decide
    · have h_eq : sigma 1 = 2 * 1 + 1 := h_qpn.2; revert h_eq; decide
  have hps_nodup : ctx.assignedPrimes.Nodup := by
    unfold BranchCtx.assignedPrimes
    rw [List.nodup_append]
    refine ⟨hctx.exact_nodup, hctx.higher_nodup, ?_⟩
    intro p hp_ex q hq_hi h_eq
    subst h_eq
    rw [List.mem_map] at hp_ex hq_hi
    rcases hp_ex with ⟨⟨p1, e1⟩, hm1, rfl⟩
    rcases hq_hi with ⟨⟨p2, k2⟩, hm2, hp_eq⟩
    simp only at hp_eq
    subst hp_eq
    rcases hctx.higher_valid p2 k2 hm2 with ⟨hp_prime, _, _, hnot_pref⟩
    exact hnot_pref ((hctx.prefix_prime_dvd p2 hp_prime).mpr ⟨e1, hm1⟩)
  have hps_sub : ctx.assignedPrimes.toFinset ⊆ N.primeFactors := by
    intro p hp
    rw [List.mem_toFinset] at hp
    unfold BranchCtx.assignedPrimes at hp
    rw [List.mem_append, List.mem_map, List.mem_map] at hp
    rcases hp with ⟨⟨p1, e1⟩, hm1, rfl⟩ | ⟨⟨p2, k2⟩, hm2, rfl⟩
    · rcases hctx.exact_valid p1 e1 hm1 with ⟨hp_prime, _, he1, hexact⟩
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p1 (by omega)) hexact.1, Nat.ne_of_gt h_qpn.1⟩
    · rcases hctx.higher_valid p2 k2 hm2 with ⟨hp_prime, hk2, hdvd, _⟩
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p2 (by omega)) hdvd, Nat.ne_of_gt h_qpn.1⟩
  have hnum_fold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc p => Nat.mul acc p) init = init * l.prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.prod_cons]
      rw [ih, nat_mul_eq, Nat.mul_assoc]
  have hden_fold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc p => Nat.mul acc (Nat.sub p 1)) init = init * (l.map (fun p => p - 1)).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, nat_mul_eq, nat_sub_eq, Nat.mul_assoc]
  have hmap_prod : ∀ (f : Nat → Nat) (l : List Nat),
      l.Nodup → (l.map f).prod = ∏ p ∈ l.toFinset, f p := by
    intro f l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      rw [Finset.prod_insert (by simp [hnd.1]), ih hnd.2]
  have hnum_q : (eulerProdNum ctx.assignedPrimes : ℚ) =
      ∏ p ∈ ctx.assignedPrimes.toFinset, (p : ℚ) := by
    unfold eulerProdNum
    rw [hnum_fold, Nat.one_mul]
    have h_nat : ctx.assignedPrimes.prod = ∏ p ∈ ctx.assignedPrimes.toFinset, p := by
      have h := hmap_prod id ctx.assignedPrimes hps_nodup
      simpa using h
    rw [h_nat, Nat.cast_prod]
  have hden_q : (eulerProdDen ctx.assignedPrimes : ℚ) =
      ∏ p ∈ ctx.assignedPrimes.toFinset, ((p : ℚ) - 1) := by
    unfold eulerProdDen
    rw [hden_fold, Nat.one_mul, hmap_prod (fun p => p - 1) ctx.assignedPrimes hps_nodup,
      Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_ge1 : 1 ≤ p := by have := (Nat.mem_primeFactors.mp (hps_sub hp)).1.two_le; omega
    rw [Nat.cast_sub hp_ge1, Nat.cast_one]
  have hden_pos : (0 : ℚ) < (eulerProdDen ctx.assignedPrimes : ℚ) := by
    rw [hden_q]
    apply Finset.prod_pos
    intro p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp (hps_sub hp)).1.two_le
    linarith
  have hratio_eq :
      (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) =
      ∏ p ∈ ctx.assignedPrimes.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [hnum_q, hden_q, Finset.prod_div_distrib]
  have h_mono :
      (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) ≤
      (N : ℚ) / (N.totient : ℚ) := by
    rw [hratio_eq]
    exact prefix_euler_prod_le_totient_ratio hN_gt1 hps_sub
  have h_primeDivides_dvd : ∀ q : Nat, ctx.primeDivides q = true → q ∣ N := by
    intro q hdivq
    unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdivq
    simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdivq
    rcases hdivq with ⟨⟨pq, eq⟩, hmq, rfl⟩ | ⟨⟨pq, kq⟩, hmq, rfl⟩
    · rcases hctx.exact_valid pq eq hmq with ⟨_, _, heq, hexq⟩
      exact dvd_trans (dvd_pow_self pq (by omega)) hexq.1
    · rcases hctx.higher_valid pq kq hmq with ⟨_, hkq, hdq, _⟩
      exact dvd_trans (dvd_pow_self pq (by omega)) hdq
  have h_ceil :
      (N : ℚ) / (N.totient : ℚ) <
      ((ctx.eulerCeilingRat.1 : ℚ) / (ctx.eulerCeilingRat.2 : ℚ)) ∧
      (0 : ℚ) < (ctx.eulerCeilingRat.2 : ℚ) := by
    unfold BranchCtx.eulerCeilingRat
    simp only [cond_eq_ite, nat_beq_eq_beq]
    split
    · rename_i hex357
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hex357
      rcases hex357 with ⟨⟨⟨p3, hm3, rfl⟩, ⟨p5, hm5, rfl⟩⟩, ⟨p7, hm7, rfl⟩⟩
      have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
      have hnot5 : ¬ (5 ∣ N) := hctx.excluded_not_dvd 5 hm5
      have hnot7 : ¬ (7 ∣ N) := hctx.excluded_not_dvd 7 hm7
      have hcop105 : N.gcd 105 = 1 := by
        have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
        have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
        have hcop7 : Nat.Coprime 7 N := ((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr hnot7
        exact ((hcop3.mul_left hcop5).mul_left hcop7).symm.gcd_eq_one
      exact ⟨qpn_totient_bound_coprime_105 h_qpn hcop105,
        by norm_num [UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN]⟩
    · split
      · rename_i hex3_19
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hex3_19
        rcases hex3_19 with ⟨⟨p3, hm3, rfl⟩, hdiv19⟩
        have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
        have hcop3 : N.gcd 3 = 1 :=
          ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
        have h19 : 19 ∣ N := h_primeDivides_dvd 19 hdiv19
        exact ⟨qpn_totient_bound_coprime_3_div_19 h_qpn hcop3 h19,
          by norm_num [UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN]⟩
      · split
        · rename_i hex35
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hex35
          rcases hex35 with ⟨⟨p3, hm3, rfl⟩, ⟨p5, hm5, rfl⟩⟩
          have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
          have hnot5 : ¬ (5 ∣ N) := hctx.excluded_not_dvd 5 hm5
          have hcop15 : N.gcd 15 = 1 := by
            have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
            have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
            exact (Nat.Coprime.mul_left hcop3 hcop5).symm.gcd_eq_one
          exact ⟨qpn_totient_bound h_qpn hcop15,
            by norm_num [UALBF.Manifest.EULER_CEILING_DEN]⟩
        · split
          · rename_i hex3
            rw [List.any_eq_true] at hex3
            rcases hex3 with ⟨p3, hm3, hp3⟩
            simp only [beq_iff_eq] at hp3
            subst hp3
            have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
            have hcop3 : N.gcd 3 = 1 :=
              ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
            exact ⟨qpn_totient_bound_coprime_3 h_qpn hcop3,
              by norm_num [UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN]⟩
          · split
            · rename_i hdiv33
              simp only [Bool.and_eq_true] at hdiv33
              have h3 : 3 ∣ N := h_primeDivides_dvd 3 hdiv33.1
              have h11 : 11 ∣ N := h_primeDivides_dvd 11 hdiv33.2
              have h33 : 33 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h11
              exact ⟨qpn_totient_bound_div_33 h_qpn h33,
                by norm_num [UALBF.Manifest.EULER_CEILING_DIV_33_DEN]⟩
            · exact ⟨qpn_totient_bound_unconditional h_qpn,
                by norm_num [UALBF.Manifest.EULER_CEILING_DIV_3_DEN]⟩
  have h_lt : (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) <
      (ctx.eulerCeilingRat.1 : ℚ) / (ctx.eulerCeilingRat.2 : ℚ) :=
    lt_of_le_of_lt h_mono h_ceil.1
  rw [div_lt_div_iff₀ hden_pos h_ceil.2] at h_lt
  have h_ge_q : ((eulerProdDen ctx.assignedPrimes : ℚ) * (ctx.eulerCeilingRat.1 : ℚ)) ≤
      ((eulerProdNum ctx.assignedPrimes : ℚ) * (ctx.eulerCeilingRat.2 : ℚ)) := by
    exact_mod_cast hleaf
  linarith


/-- Soundness of the `coprime3Omega8` leaf rule. -/
theorem checkLeaf_coprime3Omega8_sound {primeLimit : Nat} {components : List Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.coprime3Omega8 primeLimit components) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
    Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨hex3, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
  have hnot3 : ¬ (3 ∣ N) := by
    rw [List.any_eq_true] at hex3
    rcases hex3 with ⟨p, hpmem, hp3⟩
    simp only [beq_iff_eq] at hp3
    subst hp3
    exact hctx.excluded_not_dvd 3 hpmem
  have hcop3 : N.gcd 3 = 1 :=
    ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
  have hsub : N.primeFactors ⊆ components.toFinset := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, _⟩
    rw [List.mem_toFinset]
    by_cases hq_pref : q ∣ ctx.prefixProd
    · rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he⟩
      rw [List.all_eq_true] at hex_in
      have hmem_c := hex_in (q, e) he
      rw [List.any_eq_true] at hmem_c
      rcases hmem_c with ⟨c, hcmem, hcq⟩
      simp only [beq_iff_eq] at hcq
      subst hcq
      exact hcmem
    · have hq_odd : q % 2 = 1 := by
        rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
        have hq_ne2 : q ≠ 2 := by
          intro h2; subst h2
          rcases hodd with ⟨k, hk⟩; rcases hq_dvd with ⟨j, hj⟩; omega
        rcases hq_prime.eq_two_or_odd with h2 | h1
        · exact absurd h2 hq_ne2
        · exact h1
      have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
        cases h : ctx.excluded.any (fun p => p == q)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨p, hpmem, hpq⟩
          simp only [beq_iff_eq] at hpq; subst hpq
          exact hctx.excluded_not_dvd p hpmem hq_dvd
      have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
        rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
        have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
        have hq2_dvd_N : q ^ 2 ∣ N := by
          rcases hq_dvd_m with ⟨r, hr⟩
          exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
        have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
          Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        rw [hN_eq] at hq2_dvd_N
        exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
      have hNR_pos : 0 < N / ctx.prefixProd := by
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hpos := h_qpn.1; rw [hN_eq] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
        have h1 : q * q ≤ N / ctx.prefixProd := by
          have := Nat.le_of_dvd hNR_pos hq_sq_dvd; simpa [sq] using this
        have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd := Nat.div_le_div_right hN_le
        omega
      have hq_le_lim : q ≤ primeLimit := by
        by_contra hgt
        have h1 : primeLimit + 1 ≤ q := by omega
        have h2 : (primeLimit + 1) * (primeLimit + 1) ≤ q * q := Nat.mul_le_mul h1 h1
        omega
      unfold allUnexcludedOddPrimesIn at hall_odd
      rw [List.all_eq_true] at hall_odd
      have hmem_c := hall_odd q (List.mem_range.mpr (by rw [nat_add_eq]; omega))
      simp only [cond_eq_ite, nat_mod_eq, nat_beq_eq_beq, isPrimeBool_complete hq_prime,
        hq_odd, beq_self_eq_true, hq_not_ex, Bool.not_false, Bool.and_self, ↓reduceIte,
        List.any_eq_true, beq_iff_eq] at hmem_c
      rcases hmem_c with ⟨c, hcmem, rfl⟩
      exact hcmem
  have hps := coprime_3_component_bound_qpn h_qpn hcop3 hsub
  have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
  omega


/-- Soundness of the `div3Omega7` leaf rule. -/
theorem checkLeaf_div3Omega7_sound {primeLimit : Nat} {components : List Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.div3Omega7 primeLimit components) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
    Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨_, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
  have hsub : N.primeFactors ⊆ components.toFinset := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, _⟩
    rw [List.mem_toFinset]
    by_cases hq_pref : q ∣ ctx.prefixProd
    · rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he⟩
      rw [List.all_eq_true] at hex_in
      have hmem_c := hex_in (q, e) he
      rw [List.any_eq_true] at hmem_c
      rcases hmem_c with ⟨c, hcmem, hcq⟩
      simp only [beq_iff_eq] at hcq
      subst hcq
      exact hcmem
    · have hq_odd : q % 2 = 1 := by
        rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
        have hq_ne2 : q ≠ 2 := by
          intro h2; subst h2
          rcases hodd with ⟨k, hk⟩; rcases hq_dvd with ⟨j, hj⟩; omega
        rcases hq_prime.eq_two_or_odd with h2 | h1
        · exact absurd h2 hq_ne2
        · exact h1
      have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
        cases h : ctx.excluded.any (fun p => p == q)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨p, hpmem, hpq⟩
          simp only [beq_iff_eq] at hpq; subst hpq
          exact hctx.excluded_not_dvd p hpmem hq_dvd
      have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
        rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
        have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
        have hq2_dvd_N : q ^ 2 ∣ N := by
          rcases hq_dvd_m with ⟨r, hr⟩
          exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
        have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
          Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        rw [hN_eq] at hq2_dvd_N
        exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
      have hNR_pos : 0 < N / ctx.prefixProd := by
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hpos := h_qpn.1; rw [hN_eq] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
        have h1 : q * q ≤ N / ctx.prefixProd := by
          have := Nat.le_of_dvd hNR_pos hq_sq_dvd; simpa [sq] using this
        have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd := Nat.div_le_div_right hN_le
        omega
      have hq_le_lim : q ≤ primeLimit := by
        by_contra hgt
        have h1 : primeLimit + 1 ≤ q := by omega
        have h2 : (primeLimit + 1) * (primeLimit + 1) ≤ q * q := Nat.mul_le_mul h1 h1
        omega
      unfold allUnexcludedOddPrimesIn at hall_odd
      rw [List.all_eq_true] at hall_odd
      have hmem_c := hall_odd q (List.mem_range.mpr (by rw [nat_add_eq]; omega))
      simp only [cond_eq_ite, nat_mod_eq, nat_beq_eq_beq, isPrimeBool_complete hq_prime,
        hq_odd, beq_self_eq_true, hq_not_ex, Bool.not_false, Bool.and_self, ↓reduceIte,
        List.any_eq_true, beq_iff_eq] at hmem_c
      rcases hmem_c with ⟨c, hcmem, rfl⟩
      exact hcmem
  have hps := baseline_component_bound_qpn h_qpn hsub
  have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
  omega


/-- Soundness of the `abundancyOverflow` leaf rule. -/
theorem checkLeaf_abundancyOverflow_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .abundancyOverflow ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_blt_eq_decide, nat_add_eq, nat_mul_eq, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hleaf
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hR_pos : 1 ≤ N / ctx.prefixProd := by
    by_contra h0
    have h0' : N / ctx.prefixProd = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.mul_zero] at hN_eq
    have := h_qpn.1
    omega
  have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
  have hqpn_eq : sigma N = 2 * N + 1 := h_qpn.2
  rcases hleaf with hstrict | ⟨hhi_ne, hgt2⟩
  · have hsigma_R_ge : N / ctx.prefixProd ≤ sigma (N / ctx.prefixProd) := by
      unfold sigma
      have hmem : N / ctx.prefixProd ∈ (N / ctx.prefixProd).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    nlinarith
  · cases hhd : ctx.higherDivs with
    | nil => rw [hhd] at hhi_ne; simp at hhi_ne
    | cons pk rest =>
      rcases pk with ⟨p, k⟩
      have hmem : (p, k) ∈ ctx.higherDivs := by rw [hhd]; exact List.mem_cons_self ..
      rcases hctx.higher_valid p k hmem with ⟨hp_prime, hk1, hpk_dvd, hp_not_pref⟩
      have hp_dvd_N : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hpk_dvd
      have hp_cop : p.Coprime ctx.prefixProd := hp_prime.coprime_iff_not_dvd.mpr hp_not_pref
      have hp_dvd_R : p ∣ N / ctx.prefixProd := by
        rw [hN_eq] at hp_dvd_N
        exact hp_cop.dvd_of_dvd_mul_left hp_dvd_N
      have hR_gt1 : 1 < N / ctx.prefixProd :=
        lt_of_lt_of_le hp_prime.one_lt (Nat.le_of_dvd (by omega) hp_dvd_R)
      have hsigma_R_ge : N / ctx.prefixProd + 1 ≤ sigma (N / ctx.prefixProd) := by
        unfold sigma
        have hmem1 : 1 ∈ (N / ctx.prefixProd).divisors :=
          Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
        have hmemR : N / ctx.prefixProd ∈ (N / ctx.prefixProd).divisors :=
          Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
        have hsub : ({1, N / ctx.prefixProd} : Finset Nat) ⊆ (N / ctx.prefixProd).divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
        rw [Finset.sum_pair (by omega : 1 ≠ N / ctx.prefixProd)] at hsum
        simp only [id_eq] at hsum
        omega
      have hpref_pos := hctx.prefix_pos
      nlinarith


/-- Shared soundness proof for `checkAbundancyStarvation` (`abundancyStarvation` and `abundancyTailBound`). -/
private lemma checkAbundancyStarvation_sound {kMax : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkAbundancyStarvation ctx bound kMax = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkAbundancyStarvation, nat_ble_eq_decide, nat_blt_eq_decide,
    nat_add_eq, nat_mul_eq, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨hm3, hbound_gt⟩, habund_le⟩
  set m := nextOdd ctx.minPrime
  have hm_odd : m % 2 = 1 := nextOdd_odd ctx.minPrime
  have hm_ge_min : ctx.minPrime ≤ m := nextOdd_ge ctx.minPrime
  rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
  have hN_pos : 0 < N := h_qpn.1
  rcases higher_part_decomposition ctx.higherDivs N hN_pos
      (fun p k hm => ⟨(hctx.higher_valid p k hm).1, (hctx.higher_valid p k hm).2.1,
        (hctx.higher_valid p k hm).2.2.1⟩)
      hctx.higher_nodup with
    ⟨nh, hnh_pos, hnh_dvd, hnh_cop, hprod_dvd, hsigma_nh, hprime_nh⟩
  have hcop_pref_nh : ctx.prefixProd.Coprime nh := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    rcases Nat.exists_prime_and_dvd hne1 with ⟨q, hq, hqdvd⟩
    have hq_pref : q ∣ ctx.prefixProd := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
    have hq_nh : q ∣ nh := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
    have hq_mem : q ∈ ctx.higherDivs.map Prod.fst := (hprime_nh q hq).mp hq_nh
    rw [List.mem_map] at hq_mem
    rcases hq_mem with ⟨⟨q', k'⟩, hm, rfl⟩
    exact (hctx.higher_valid q' k' hm).2.2.2 hq_pref
  have hLH_dvd : ctx.prefixProd * nh ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_pref_nh hctx.prefix_dvd hnh_dvd
  have hLH_pos : 0 < ctx.prefixProd * nh := Nat.mul_pos hctx.prefix_pos hnh_pos
  set nt := N / (ctx.prefixProd * nh)
  have hN_split : N = ctx.prefixProd * nh * nt := (Nat.mul_div_cancel' hLH_dvd).symm
  have hnt_pos : 0 < nt := by
    by_contra h0
    have h0' : nt = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.mul_zero] at hN_split
    omega
  have hcop_LH_nt : (ctx.prefixProd * nh).Coprime nt := by
    apply Nat.Coprime.mul_left
    · have hnt_dvd : nt ∣ N / ctx.prefixProd := by
        rcases hLH_dvd with ⟨r, hr⟩
        have h1 : nt = r := by rw [show nt = N / (ctx.prefixProd * nh) from rfl, hr, Nat.mul_div_cancel_left _ hLH_pos]
        have h2 : N / ctx.prefixProd = nh * r := by
          rw [hr, Nat.mul_assoc, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [h1, h2]
        exact dvd_mul_left r nh
      exact Nat.Coprime.coprime_dvd_right hnt_dvd hctx.prefix_coprime
    · have hnt_dvd : nt ∣ N / nh := by
        rcases hLH_dvd with ⟨r, hr⟩
        have h1 : nt = r := by rw [show nt = N / (ctx.prefixProd * nh) from rfl, hr, Nat.mul_div_cancel_left _ hLH_pos]
        have h2 : N / nh = ctx.prefixProd * r := by
          have hr' : N = nh * (ctx.prefixProd * r) := by rw [hr]; ring
          rw [hr', Nat.mul_div_cancel_left _ hnh_pos]
        rw [h1, h2]
        exact dvd_mul_left r ctx.prefixProd
      exact Nat.Coprime.coprime_dvd_right hnt_dvd hnh_cop
  set L := nt.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted_le ⊢
    rw [List.nodup_iff_injective_getElem] at hL_nodup
    intro i j hi hj hij
    have hle := hL_sorted_le i j hi hj hij
    have hne : L[i] ≠ L[j] :=
      fun heq => Nat.ne_of_lt hij (Fin.mk.inj (@hL_nodup ⟨i, hi⟩ ⟨j, hj⟩ heq))
    omega
  have hL_mem : ∀ q, q ∈ L ↔ q ∈ nt.primeFactors := fun q => Finset.mem_sort _
  have hL_odd : ∀ q ∈ L, q % 2 = 1 := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
    exact odd_prime_of_dvd_odd hodd_N hpf.1 (by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _)
  have hL_ge : ∀ q ∈ L, m ≤ q := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
    have hq_dvd_N : q ∣ N := by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
      intro hd
      have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left hd nh) hpf.2.1
      rw [hcop_LH_nt.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_not_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by
      intro k hm
      have hq_nh : q ∣ nh := (hprime_nh q hpf.1).mpr (List.mem_map.mpr ⟨(q, k), hm, rfl⟩)
      have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt :=
        Nat.dvd_gcd (dvd_mul_of_dvd_right hq_nh ctx.prefixProd) hpf.2.1
      rw [hcop_LH_nt.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_ge_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref hq_not_hi
    exact nextOdd_le_of_odd (hL_odd q hq) hq_ge_min
  have hlist_bounds := odd_sorted_list_ge L m hm_odd hL_sorted hL_ge hL_odd
  have hsq_dvd_nt : (L.map (fun q => q * q)).prod ∣ nt := by
    have haux : ∀ (xs : List Nat), xs.Nodup → (∀ q ∈ xs, q.Prime ∧ q * q ∣ nt) →
        (xs.map (fun q => q * q)).prod ∣ nt := by
      intro xs hnd hall
      induction xs with
      | nil => simp
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons]
        rcases hall x (List.mem_cons_self ..) with ⟨hx_prime, hx_sq_dvd⟩
        have hrest_dvd := ih hnd.2 (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        have hcop_x : (x * x).Coprime (rest.map (fun q => q * q)).prod := by
          have hcop_single : ∀ ys : List Nat, (∀ y ∈ ys, y.Prime ∧ x ≠ y) →
              (x * x).Coprime (ys.map (fun q => q * q)).prod := by
            intro ys hys
            induction ys with
            | nil => simp
            | cons y ys' ihy =>
              simp only [List.map_cons, List.prod_cons]
              rcases hys y (List.mem_cons_self ..) with ⟨hy_prime, hxy⟩
              have hc : x.Coprime y := (Nat.coprime_primes hx_prime hy_prime).mpr hxy
              have hc2 : (x * x).Coprime (y * y) :=
                Nat.Coprime.mul_left (Nat.Coprime.mul_right hc hc) (Nat.Coprime.mul_right hc hc)
              exact Nat.Coprime.mul_right hc2 (ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz)))
          exact hcop_single rest (fun y hy => ⟨(hall y (List.mem_cons_of_mem _ hy)).1,
            fun heq => hnd.1 (heq ▸ hy)⟩)
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_x hx_sq_dvd hrest_dvd
    apply haux L hL_nodup
    intro q hq
    have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
    refine ⟨hpf.1, ?_⟩
    have hq_dvd_N : q ∣ N := by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_dvd_root : q ∣ rootN := hpf.1.dvd_of_dvd_pow (by rw [← hrootN]; exact hq_dvd_N)
    have hq2_dvd_N : q * q ∣ N := by
      rcases hq_dvd_root with ⟨r, hr⟩
      exact ⟨r * r, by rw [hrootN, hr]; ring⟩
    have hq_not_LH : ¬ (q ∣ ctx.prefixProd * nh) := by
      intro hd
      have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt := Nat.dvd_gcd hd hpf.2.1
      rw [hcop_LH_nt.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hcop_q2 : (q * q).Coprime (ctx.prefixProd * nh) := by
      have hc := hpf.1.coprime_iff_not_dvd.mpr hq_not_LH
      exact Nat.Coprime.mul_left hc hc
    rw [hN_split] at hq2_dvd_N
    exact hcop_q2.dvd_of_dvd_mul_left hq2_dvd_N
  have hlen_le : L.length ≤ kMax := by
    by_contra hgt
    have hge : kMax + 1 ≤ L.length := by omega
    have h1 : oddSqProd m (kMax + 1) ≤ oddSqProd m L.length := oddSqProd_mono hm3 hge
    have h2 : (L.map (fun q => q * q)).prod ≤ nt := Nat.le_of_dvd hnt_pos hsq_dvd_nt
    have h3 : ctx.forcedDiv ≤ ctx.prefixProd * nh := by
      unfold BranchCtx.forcedDiv
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hnh_pos hprod_dvd)
    have h4 : ctx.forcedDiv * oddSqProd m (kMax + 1) ≤ N := by
      calc ctx.forcedDiv * oddSqProd m (kMax + 1)
          ≤ (ctx.prefixProd * nh) * nt := Nat.mul_le_mul h3 (le_trans (le_trans h1 hlist_bounds.1) h2)
        _ = N := hN_split.symm
    omega
  have hprod_eq_num : L.prod = ∏ q ∈ nt.primeFactors, q := by
    have := list_sort_prod_eq_finset_prod nt.primeFactors (fun q => q)
    simpa [L] using this
  have hprod_eq_den : (L.map (fun q => q - 1)).prod = ∏ q ∈ nt.primeFactors, (q - 1) := by
    exact list_sort_prod_eq_finset_prod nt.primeFactors (fun q => q - 1)
  have hnt_sigma := sigma_mul_primeFactors_le nt hnt_pos
  rw [← hprod_eq_num, ← hprod_eq_den] at hnt_sigma
  have hnt_den_pos : 0 < (L.map (fun q => q - 1)).prod := by
    rw [hprod_eq_den]
    apply Finset.prod_pos
    intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1.two_le
    omega
  have hnt_tail_k : sigma nt * oddTailDen m L.length ≤ nt * oddTailNum m L.length := by
    have hmul : sigma nt * oddTailDen m L.length * (L.map (fun q => q - 1)).prod ≤
        nt * oddTailNum m L.length * (L.map (fun q => q - 1)).prod := by
      calc sigma nt * oddTailDen m L.length * (L.map (fun q => q - 1)).prod
          = (sigma nt * (L.map (fun q => q - 1)).prod) * oddTailDen m L.length := by ring
        _ ≤ (nt * L.prod) * oddTailDen m L.length := Nat.mul_le_mul_right _ hnt_sigma
        _ = nt * (L.prod * oddTailDen m L.length) := by ring
        _ ≤ nt * ((L.map (fun q => q - 1)).prod * oddTailNum m L.length) :=
            Nat.mul_le_mul_left _ hlist_bounds.2
        _ = nt * oddTailNum m L.length * (L.map (fun q => q - 1)).prod := by ring
    exact Nat.le_of_mul_le_mul_right hmul hnt_den_pos
  have hnt_tail : sigma nt * oddTailDen m kMax ≤ nt * oddTailNum m kMax := by
    have hmono := oddTail_ratio_mono hm3 hlen_le
    have hden_k_pos : 0 < oddTailDen m L.length := oddTailDen_pos m L.length hm3
    have hmul : sigma nt * oddTailDen m kMax * oddTailDen m L.length ≤
        nt * oddTailNum m kMax * oddTailDen m L.length := by
      calc sigma nt * oddTailDen m kMax * oddTailDen m L.length
          = (sigma nt * oddTailDen m L.length) * oddTailDen m kMax := by ring
        _ ≤ (nt * oddTailNum m L.length) * oddTailDen m kMax := Nat.mul_le_mul_right _ hnt_tail_k
        _ = nt * (oddTailNum m L.length * oddTailDen m kMax) := by ring
        _ ≤ nt * (oddTailDen m L.length * oddTailNum m kMax) := Nat.mul_le_mul_left _ hmono
        _ = nt * oddTailNum m kMax * oddTailDen m L.length := by ring
    exact Nat.le_of_mul_le_mul_right hmul hden_k_pos
  have hsigma_N : sigma N = ctx.sigmaPrefix * sigma nh * sigma nt := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_split]
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop_LH_nt, Nat.Coprime.sum_divisors_mul hcop_pref_nh]
  set aNum := ctx.sigmaPrefix * higherDivNum ctx.higherDivs * oddTailNum m kMax
  set aDen := ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen m kMax
  have haDen_pos : 0 < aDen :=
    Nat.mul_pos (Nat.mul_pos hctx.prefix_pos
      (higherDivDen_pos ctx.higherDivs (fun p k hm => (hctx.higher_valid p k hm).1)))
      (oddTailDen_pos m kMax hm3)
  have hsigma_le : sigma N * aDen ≤ N * aNum := by
    rw [hsigma_N, hN_split]
    calc ctx.sigmaPrefix * sigma nh * sigma nt *
          (ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen m kMax)
        = ctx.sigmaPrefix * ctx.prefixProd *
          ((sigma nh * higherDivDen ctx.higherDivs) * (sigma nt * oddTailDen m kMax)) := by ring
      _ ≤ ctx.sigmaPrefix * ctx.prefixProd *
          ((nh * higherDivNum ctx.higherDivs) * (nt * oddTailNum m kMax)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hsigma_nh hnt_tail)
      _ = ctx.prefixProd * nh * nt * aNum := by ring
  have hle2 : sigma N * aDen ≤ (2 * N) * aDen := by
    calc sigma N * aDen ≤ N * aNum := hsigma_le
      _ ≤ N * (2 * aDen) := Nat.mul_le_mul_left N habund_le
      _ = (2 * N) * aDen := by ring
  have hsigma_le_2N : sigma N ≤ 2 * N := Nat.le_of_mul_le_mul_right hle2 haDen_pos
  have hqpn_eq := h_qpn.2
  omega

/-- Soundness of the `abundancyStarvation` leaf rule. -/
theorem checkLeaf_abundancyStarvation_sound {kMax : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.abundancyStarvation kMax) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkAbundancyStarvation_sound hleaf hctx hN_le h_qpn

/-- Soundness of the `abundancyTailBound` leaf rule. -/
theorem checkLeaf_abundancyTailBound_sound {kMax : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.abundancyTailBound kMax) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkAbundancyStarvation_sound hleaf hctx hN_le h_qpn

/-- Shared soundness proof for `checkLastPrimeDiscriminant` (`lastPrimeDiscriminant` and `singlePrimeQuadratic`). -/
private lemma checkLastPrimeDiscriminant_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLastPrimeDiscriminant ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLastPrimeDiscriminant, nat_ble_eq_decide, nat_blt_eq_decide,
    nat_beq_eq_beq, nat_add_eq, nat_mul_eq, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
  rcases hleaf with ⟨⟨⟨⟨hhi_empty, hm3⟩, hm4_gt⟩, hnot_nl⟩, hno_sq⟩
  set m := nextOdd ctx.minPrime
  have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
  rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
  set R := N / ctx.prefixProd
  have hN_eq : N = ctx.prefixProd * R := (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hR_pos : 0 < R := by
    by_contra h0
    have h0' : R = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.mul_zero] at hN_eq
    have := h_qpn.1
    omega
  have hR_prime_ge : ∀ q ∈ R.primeFactors, m ≤ q ∧ q % 2 = 1 ∧ ¬ (q ∣ ctx.prefixProd) := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp hq
    have hq_dvd_N : q ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
      intro hd
      have hgcd : q ∣ Nat.gcd ctx.prefixProd R := Nat.dvd_gcd hd hpf.2.1
      rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_odd := odd_prime_of_dvd_odd hodd_N hpf.1 hq_dvd_N
    have hq_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref (by simp [hhi_nil])
    exact ⟨nextOdd_le_of_odd hq_odd hq_min, hq_odd, hq_not_pref⟩
  have hR_sq : ∃ z, R = z * z := by
    rcases hctx.prefix_sq with ⟨a, ha⟩
    have ha2 : a ^ 2 ∣ rootN ^ 2 := by rw [← ha, ← hrootN]; exact hctx.prefix_dvd
    rcases (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ha2 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h1 : ctx.prefixProd * R = ctx.prefixProd * (z * z) := by
      rw [← hN_eq, hrootN, hz, ha]; ring
    exact Nat.eq_of_mul_eq_mul_left hctx.prefix_pos h1
  rcases hR_sq with ⟨z, hz⟩
  by_cases hR1 : R = 1
  · rw [hR1, Nat.mul_one] at hN_eq
    have hsig : sigma N = ctx.sigmaPrefix := by rw [hN_eq, hctx.prefix_sigma]
    have hqpn_eq := h_qpn.2
    rw [hsig, hN_eq] at hqpn_eq
    exact hnot_nl hqpn_eq
  · have hR_gt1 : 1 < R := by omega
    rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hR_gt1) with ⟨q, hq_prime, hq_dvd_R⟩
    have hq_mem : q ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_R, Nat.ne_of_gt hR_pos⟩
    rcases hR_prime_ge q hq_mem with ⟨hq_ge, hq_odd, hq_not_pref⟩
    have hq_dvd_z : q ∣ z := (hq_prime.dvd_mul.mp (by rw [← hz]; exact hq_dvd_R)).elim id id
    rcases hq_dvd_z with ⟨u, hu⟩
    have hR_qu : R = q * q * (u * u) := by rw [hz, hu]; ring
    have hu_pos : 0 < u := by
      by_contra h0
      have : u = 0 := by omega
      rw [this] at hR_qu
      simp at hR_qu
      omega
    by_cases hu1 : u = 1
    · subst hu1
      simp only [Nat.mul_one] at hR_qu
      rw [hR_qu] at hN_eq
      exact noSinglePrimeSquareSolution_sound hno_sq hctx hN_le h_qpn hq_prime hq_odd hq_ge hq_not_pref hN_eq
    · have hu_gt1 : 1 < u := by omega
      rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hu_gt1) with ⟨r, hr_prime, hr_dvd_u⟩
      have hr_dvd_R : r ∣ R := by rw [hR_qu]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_u u) _
      have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
      rcases hR_prime_ge r hr_mem with ⟨hr_ge, _, _⟩
      have hr_le_u : r ≤ u := Nat.le_of_dvd hu_pos hr_dvd_u
      have hR_ge_m4 : m * m * m * m ≤ R := by
        rw [hR_qu]
        have h1 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
        have h2 : m * m ≤ u * u := Nat.mul_le_mul (le_trans hr_ge hr_le_u) (le_trans hr_ge hr_le_u)
        calc m * m * m * m = (m * m) * (m * m) := by ring
          _ ≤ (q * q) * (u * u) := Nat.mul_le_mul h1 h2
      have hN_gt : bound < N := by
        have hm4_eq : m * m * (m * m) = m * m * m * m := by ring
        rw [hm4_eq] at hm4_gt
        calc bound < ctx.prefixProd * (m * m * m * m) := hm4_gt
          _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m4
          _ = N := hN_eq.symm
      omega

/-- Soundness of the `lastPrimeDiscriminant` leaf rule. -/
theorem checkLeaf_lastPrimeDiscriminant_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .lastPrimeDiscriminant ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkLastPrimeDiscriminant_sound hleaf hctx hN_le h_qpn

/-- Soundness of the `singlePrimeQuadratic` leaf rule. -/
theorem checkLeaf_singlePrimeQuadratic_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .singlePrimeQuadratic ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkLastPrimeDiscriminant_sound hleaf hctx hN_le h_qpn

/-- Soundness of the `twoPrimeTerminal` leaf rule. -/
theorem checkLeaf_twoPrimeTerminal_sound {pMax : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.twoPrimeTerminal pMax) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, cond_eq_ite, nat_ble_eq_decide, nat_blt_eq_decide, nat_beq_eq_beq,
    nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
  rcases hleaf with ⟨⟨⟨⟨⟨⟨hhi_empty, hm3⟩, hm6_gt⟩, hpmax4_gt⟩, hnot_nl⟩, hno_sq⟩, hloop⟩
  set m := nextOdd ctx.minPrime
  have hm_odd : m % 2 = 1 := nextOdd_odd ctx.minPrime
  have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
  rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
  set R := N / ctx.prefixProd
  have hN_eq : N = ctx.prefixProd * R := (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hR_pos : 0 < R := by
    by_contra h0
    have h0' : R = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.mul_zero] at hN_eq
    have := h_qpn.1
    omega
  have hR_prime_info : ∀ q ∈ R.primeFactors, m ≤ q ∧ q % 2 = 1 ∧ ¬ (q ∣ ctx.prefixProd) := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp hq
    have hq_dvd_N : q ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
      intro hd
      have hgcd : q ∣ Nat.gcd ctx.prefixProd R := Nat.dvd_gcd hd hpf.2.1
      rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_odd := odd_prime_of_dvd_odd hodd_N hpf.1 hq_dvd_N
    have hq_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref (by simp [hhi_nil])
    exact ⟨nextOdd_le_of_odd hq_odd hq_min, hq_odd, hq_not_pref⟩
  have hR_sq : ∃ z, R = z * z := by
    rcases hctx.prefix_sq with ⟨a, ha⟩
    have ha2 : a ^ 2 ∣ rootN ^ 2 := by rw [← ha, ← hrootN]; exact hctx.prefix_dvd
    rcases (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ha2 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h1 : ctx.prefixProd * R = ctx.prefixProd * (z * z) := by
      rw [← hN_eq, hrootN, hz, ha]; ring
    exact Nat.eq_of_mul_eq_mul_left hctx.prefix_pos h1
  rcases hR_sq with ⟨z, hz⟩
  by_cases hR1 : R = 1
  · rw [hR1, Nat.mul_one] at hN_eq
    have hsig : sigma N = ctx.sigmaPrefix := by rw [hN_eq, hctx.prefix_sigma]
    have hqpn_eq := h_qpn.2
    rw [hsig, hN_eq] at hqpn_eq
    exact hnot_nl hqpn_eq
  · have hz_pos : 0 < z := by
      by_contra h0
      have : z = 0 := by omega
      rw [this] at hz
      simp at hz
      omega
    have hz_gt1 : 1 < z := by
      by_contra hle
      have : z = 1 := by omega
      rw [this] at hz
      omega
    -- Pick the smallest prime factor p of z (hence of R).
    set p := z.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hz_gt1)
    have hp_dvd_z : p ∣ z := Nat.minFac_dvd z
    have hp_dvd_R : p ∣ R := by rw [hz]; exact dvd_mul_of_dvd_left hp_dvd_z z
    have hp_mem : p ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_R, Nat.ne_of_gt hR_pos⟩
    rcases hR_prime_info p hp_mem with ⟨hp_ge, hp_odd, hp_not_pref⟩
    rcases hp_dvd_z with ⟨u, hu⟩
    have hR_pu : R = p * p * (u * u) := by rw [hz, hu]; ring
    have hu_pos : 0 < u := by
      by_contra h0
      have : u = 0 := by omega
      rw [this] at hu
      simp at hu
      omega
    by_cases hu1 : u = 1
    · subst hu1
      simp only [Nat.mul_one] at hR_pu
      rw [hR_pu] at hN_eq
      exact noSinglePrimeSquareSolution_sound hno_sq hctx hN_le h_qpn hp_prime hp_odd hp_ge hp_not_pref hN_eq
    · have hu_gt1 : 1 < u := by omega
      set q := u.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (Nat.ne_of_gt hu_gt1)
      have hq_dvd_u : q ∣ u := Nat.minFac_dvd u
      have hq_dvd_z : q ∣ z := by rw [hu]; exact dvd_mul_of_dvd_right hq_dvd_u p
      have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_z
      have hq_dvd_R : q ∣ R := by rw [hR_pu]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq_dvd_u u) _
      have hq_mem : q ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_R, Nat.ne_of_gt hR_pos⟩
      rcases hR_prime_info q hq_mem with ⟨hq_ge, hq_odd, hq_not_pref⟩
      rcases hq_dvd_u with ⟨v, hv⟩
      have hR_pqv : R = p * p * (q * q) * (v * v) := by rw [hR_pu, hv]; ring
      have hv_pos : 0 < v := by
        by_contra h0
        have : v = 0 := by omega
        rw [this] at hv
        simp at hv
        omega
      -- v must be 1, otherwise R >= m^6 so N > bound
      have hv1 : v = 1 := by
        by_contra hv_ne
        have hv_gt1 : 1 < v := by omega
        rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hv_gt1) with ⟨r, hr_prime, hr_dvd_v⟩
        have hr_dvd_R : r ∣ R := by rw [hR_pqv]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_v v) _
        have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
        rcases hR_prime_info r hr_mem with ⟨hr_ge, _, _⟩
        have hr_le_v : r ≤ v := Nat.le_of_dvd hv_pos hr_dvd_v
        have hR_ge_m6 : m * m * m * m * m * m ≤ R := by
          rw [hR_pqv]
          have h1 : m * m ≤ p * p := Nat.mul_le_mul hp_ge hp_ge
          have h2 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
          have h3 : m * m ≤ v * v := Nat.mul_le_mul (le_trans hr_ge hr_le_v) (le_trans hr_ge hr_le_v)
          calc m * m * m * m * m * m = (m * m) * (m * m) * (m * m) := by ring
            _ ≤ (p * p) * (q * q) * (v * v) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        have hN_gt : bound < N := by
          have hm6_eq : m * m * (m * m) * (m * m) = m * m * m * m * m * m := by ring
          rw [hm6_eq] at hm6_gt
          calc bound < ctx.prefixProd * (m * m * m * m * m * m) := hm6_gt
            _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m6
            _ = N := hN_eq.symm
        omega
      subst hv1
      simp only [Nat.mul_one] at hR_pqv
      -- Since p <= q, p^4 <= p^2 * q^2 = R <= bound / N_L, so p <= pMax!
      have hp_le_pMax : p ≤ pMax := by
        by_contra hgt
        have hge : pMax + 1 ≤ p := by omega
        have hp4_le_R : (pMax + 1) * (pMax + 1) * (pMax + 1) * (pMax + 1) ≤ R := by
          rw [hR_pqv]
          have h1 : (pMax + 1) * (pMax + 1) ≤ p * p := Nat.mul_le_mul hge hge
          have h2 : (pMax + 1) * (pMax + 1) ≤ q * q := Nat.mul_le_mul (le_trans hge hp_le_q) (le_trans hge hp_le_q)
          calc (pMax + 1) * (pMax + 1) * (pMax + 1) * (pMax + 1)
              = ((pMax + 1) * (pMax + 1)) * ((pMax + 1) * (pMax + 1)) := by ring
            _ ≤ (p * p) * (q * q) := Nat.mul_le_mul h1 h2
        have hN_gt : bound < N := by
          have hpmax4_eq : (pMax + 1) * (pMax + 1) * ((pMax + 1) * (pMax + 1)) =
              (pMax + 1) * (pMax + 1) * (pMax + 1) * (pMax + 1) := by ring
          rw [hpmax4_eq] at hpmax4_gt
          calc bound < ctx.prefixProd * ((pMax + 1) * (pMax + 1) * (pMax + 1) * (pMax + 1)) := hpmax4_gt
            _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hp4_le_R
            _ = N := hN_eq.symm
        omega
      have hnot_lt : ¬ (pMax < m) := by omega
      simp only [hnot_lt, ↓reduceIte] at hloop
      have hp_not_exact : ctx.hasExactPrime p = false := by
        cases h : ctx.hasExactPrime p
        · rfl
        · exfalso
          unfold BranchCtx.hasExactPrime at h
          rw [List.any_eq_true] at h
          rcases h with ⟨⟨p', e'⟩, hm, heq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at heq
          rw [heq] at hm
          exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
      have hp_not_excl : ctx.excluded.any (fun r => r == p) = false := by
        cases h : ctx.excluded.any (fun r => r == p)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨r, hm, heq⟩
          simp only [beq_iff_eq] at heq
          rw [heq] at hm
          exact hctx.excluded_not_dvd p hm (by rw [hN_eq]; exact dvd_mul_of_dvd_right hp_dvd_R _)
      rcases checkTwoPrimeLoop_at hloop hp_ge hp_le_pMax (by omega) (by omega)
          (isPrimeBool_complete hp_prime) hp_odd hp_not_exact hp_not_excl with
        ⟨hok_p2q2, hok_p4⟩
      by_cases hpq : p = q
      · have hNp4 : N = ctx.prefixProd * (p * p * p * p) := by rw [hN_eq, hR_pqv, ← hpq]; ring
        rcases hok_p4 with hgt | hne
        · rw [← hNp4] at hgt; omega
        · have hcop_p4 : ctx.prefixProd.Coprime (p ^ 4) :=
            Nat.Coprime.pow_right 4 (hp_prime.coprime_iff_not_dvd.mpr hp_not_pref).symm
          have hsig_N : sigma N = ctx.sigmaPrefix * sigmaPrimePow p 4 := by
            have hNp4' : N = ctx.prefixProd * p ^ 4 := by rw [hNp4]; ring
            rw [hNp4', hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime 4]
            unfold sigma
            exact Nat.Coprime.sum_divisors_mul hcop_p4
          have hqpn_eq := h_qpn.2
          rw [hsig_N, hNp4] at hqpn_eq
          exact hne hqpn_eq
      · -- p < q, both odd primes, so p + 2 <= q, and ExactValuation p 2 N!
        have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hpq
        have hp2_le_q : p + 2 ≤ q := by omega
        have hexact_p : ExactValuation p 2 N := by
          have hNpq : N = ctx.prefixProd * (p * p) * (q * q) := by rw [hN_eq, hR_pqv]; ring
          constructor
          · exact ⟨ctx.prefixProd * (q * q), by rw [hNpq]; ring⟩
          · intro h3
            have hcop_p3 : (p ^ 3).Coprime (ctx.prefixProd * (q * q)) := by
              apply Nat.Coprime.pow_left
              apply Nat.Coprime.mul_right
              · exact hp_prime.coprime_iff_not_dvd.mpr hp_not_pref
              · have hc := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
                exact Nat.Coprime.mul_right hc hc
            have hN_rearr : N = (ctx.prefixProd * (q * q)) * (p * p) := by rw [hNpq]; ring
            rw [hN_rearr] at h3
            have hp3_dvd_p2 : p ^ 3 ∣ p * p := hcop_p3.dvd_of_dvd_mul_left h3
            have hle := Nat.le_of_dvd (Nat.mul_pos hp_prime.pos hp_prime.pos) hp3_dvd_p2
            have hp2 := hp_prime.two_le
            have : p ^ 3 = p * p * p := by ring
            nlinarith
        have hctx_p := ctxHolds_withExact (e := 1) hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact hexact_p
        have hq_not_pref' : ¬ (q ∣ (ctx.withExact p 1).prefixProd) := by
          simp only [BranchCtx.withExact]
          intro hd
          rcases hq_prime.dvd_mul.mp hd with h1 | h2
          · exact hq_not_pref h1
          · have := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow h2)
            exact hpq this.symm
        have hN_p_q2 : N = (ctx.withExact p 1).prefixProd * (q * q) := by
          simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq]
          rw [hN_eq, hR_pqv]
          ring
        exact noSinglePrimeSquareSolution_sound hok_p2q2 hctx_p hN_le h_qpn
          hq_prime hq_odd hp2_le_q hq_not_pref' hN_p_q2


end UALBF.Certificate.Soundness
