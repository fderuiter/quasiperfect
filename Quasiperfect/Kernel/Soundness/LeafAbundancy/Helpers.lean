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

lemma list_sort_prod_eq_finset_prod (s : Finset Nat) (f : Nat → Nat) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ q ∈ s, f q := by
  change ((↑(s.sort (· ≤ ·)) : Multiset Nat).map f).prod = (s.val.map f).prod
  rw [Finset.sort_eq]

lemma sigma_prime_pow_mul_pred_lt {p : Nat} (hp : p.Prime) (k : Nat) :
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

lemma sigma_prime_pow_mul_pred_le {p : Nat} (hp : p.Prime) (k : Nat) :
    sigma (p ^ k) * (p - 1) ≤ p * p ^ k :=
  Nat.le_of_lt (sigma_prime_pow_mul_pred_lt hp k)

lemma higherDivNum_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => Nat.mul acc pk.1) init = init * higherDivNum hs := by
  unfold higherDivNum
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.mul init pk.1), ih (Nat.mul 1 pk.1),
      nat_mul_eq, nat_mul_eq, Nat.one_mul, Nat.mul_assoc]

lemma higherDivNum_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivNum ((p, k) :: rest) = p * higherDivNum rest := by
  unfold higherDivNum
  simp only [List.foldl_cons, nat_mul_eq, Nat.one_mul]
  exact higherDivNum_foldl_mul rest p

lemma higherDivDen_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => Nat.mul acc (Nat.sub pk.1 1)) init = init * higherDivDen hs := by
  unfold higherDivDen
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.mul init (Nat.sub pk.1 1)), ih (Nat.mul 1 (Nat.sub pk.1 1)),
      nat_mul_eq, nat_mul_eq, nat_sub_eq, Nat.one_mul, Nat.mul_assoc]

lemma higherDivDen_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivDen ((p, k) :: rest) = (p - 1) * higherDivDen rest := by
  unfold higherDivDen
  simp only [List.foldl_cons, nat_mul_eq, nat_sub_eq, Nat.one_mul]
  exact higherDivDen_foldl_mul rest (p - 1)

lemma higherDivDen_pos (hs : List (Nat × Nat))
    (hvalid : ∀ p k, (p, k) ∈ hs → p.Prime) :
    0 < higherDivDen hs := by
  induction hs with
  | nil => unfold higherDivDen; decide
  | cons pk rest ih =>
    rw [higherDivDen_cons]
    have hp := hvalid pk.1 pk.2 (List.mem_cons_self ..)
    have hp2 := hp.two_le
    exact Nat.mul_pos (by omega) (ih (fun p k hm => hvalid p k (List.mem_cons_of_mem _ hm)))

lemma oddTailDen_pos (m k : Nat) (hm : 3 ≤ m) : 0 < oddTailDen m k := by
  induction k with
  | zero => unfold oddTailDen; decide
  | succ k' ih =>
    unfold oddTailDen
    simp only [nat_mul_eq, nat_sub_eq, nat_add_eq]
    exact Nat.mul_pos ih (by omega)

lemma oddSqProd_pos (m k : Nat) (hm : 3 ≤ m) : 0 < oddSqProd m k := by
  induction k with
  | zero => unfold oddSqProd; decide
  | succ k' ih =>
    unfold oddSqProd
    simp only [nat_mul_eq, nat_add_eq]
    exact Nat.mul_pos ih (Nat.mul_pos (by omega) (by omega))

lemma oddSqProd_mono {m k1 k2 : Nat} (hm : 3 ≤ m) (hle : k1 ≤ k2) :
    oddSqProd m k1 ≤ oddSqProd m k2 := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k' _ ih =>
    have hge1 : 1 ≤ (m + 2 * k') * (m + 2 * k') := by nlinarith
    calc oddSqProd m k1 ≤ oddSqProd m k' := ih
      _ = oddSqProd m k' * 1 := (Nat.mul_one _).symm
      _ ≤ oddSqProd m k' * ((m + 2 * k') * (m + 2 * k')) := Nat.mul_le_mul_left _ hge1
      _ = oddSqProd m (k' + 1) := rfl

lemma oddTail_ratio_mono {m k1 k2 : Nat} (hm : 3 ≤ m) (hle : k1 ≤ k2) :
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

lemma ratio_antitone {a b : Nat} (hb : 2 ≤ b) (hab : b ≤ a) :
    a * (b - 1) ≤ (a - 1) * b := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

lemma sigma_mul_primeFactors_le (M : Nat) (hM : 0 < M) :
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

lemma odd_sorted_list_ge (L : List Nat) (m : Nat)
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

lemma higher_part_decomposition (hs : List (Nat × Nat)) (N : Nat) (hN : 0 < N)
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


end UALBF.Certificate.Soundness
