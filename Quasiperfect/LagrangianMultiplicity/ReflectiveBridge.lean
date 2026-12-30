import Quasiperfect.LagrangianMultiplicity.Combinators

/-!
# Pure-Kernel Reflective Certificate Checkers for `Ω(N)` and `τ(N)`
-/

namespace UALBF.QPN.LagrangianMultiplicity

open Finset Nat
open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! #### `Ω(N)` Reflective Certificate Checkers -/

/-- Pure-kernel check that every prime `p < P_cut` not in `excluded` satisfies
    `(p / (p - 1))^M ≤ (r_num / r_den)^(v_min p)`. -/
def checkOmegaNonDeficits (P_cut M r_num r_den : ℕ) (v_min : ℕ → ℕ)
    (excluded : List ℕ) : Bool :=
  (List.range P_cut).all fun p =>
    !isPrimeCheck p || excluded.contains p ||
      decide (p ^ M * r_den ^ (v_min p) ≤ (p - 1) ^ M * r_num ^ (v_min p))

/-- Pure-kernel check that every `p ∈ deficits` has `2 ≤ p` and
    `(r_num / r_den)^(v_min p) ≤ (p / (p - 1))^M`. -/
def checkOmegaDeficits (M r_num r_den : ℕ) (v_min : ℕ → ℕ)
    (deficits : List ℕ) : Bool :=
  deficits.all fun p =>
    decide (2 ≤ p) &&
      decide (r_num ^ (v_min p) * (p - 1) ^ M ≤ r_den ^ (v_min p) * p ^ M)

/-- Pure-kernel factored cleared-denominator check for
    `(r_num / r_den)^E < 2^M / ∏_{p ∈ S} ((p/(p-1))^M / (r_num/r_den)^(v_min p))`. -/
def checkOmegaTargetNat (E M r_num r_den : ℕ) (v_min : ℕ → ℕ) (S : List ℕ) : Bool :=
  let P_num := S.prod
  let P_den := (S.map (fun p => p - 1)).prod
  let V_sum := (S.map v_min).sum
  decide (r_num ^ E * r_den ^ V_sum * P_num ^ M <
    2 ^ M * r_den ^ E * r_num ^ V_sum * P_den ^ M)

private lemma checkOmegaNonDeficits_sound {P_cut M r_num r_den : ℕ}
    {v_min : ℕ → ℕ} {excluded : List ℕ}
    (hr_den : 0 < r_den)
    (hcheck : checkOmegaNonDeficits P_cut M r_num r_den v_min excluded = true) :
    ∀ p, p.Prime → p < P_cut → p ∉ excluded →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ ((r_num : ℚ) / (r_den : ℚ)) ^ (v_min p) := by
  intro p hp hlt hnot
  unfold checkOmegaNonDeficits at hcheck
  rw [List.all_eq_true] at hcheck
  have hmem := hcheck p (List.mem_range.mpr hlt)
  have hpc : isPrimeCheck p = true := isPrimeCheck_of_prime hp
  have hcont : excluded.contains p = false := by
    cases hc : excluded.contains p
    · rfl
    · exact absurd (List.elem_iff.mp hc) hnot
  simp only [hpc, Bool.not_true, Bool.false_or, hcont, decide_eq_true_eq] at hmem
  exact rat_euler_pow_le_rat_pow hp.two_le hr_den hmem

private lemma checkOmegaDeficits_sound {M r_num r_den : ℕ}
    {v_min : ℕ → ℕ} {deficits : List ℕ}
    (hr_den : 0 < r_den)
    (hcheck : checkOmegaDeficits M r_num r_den v_min deficits = true) :
    (∀ p ∈ deficits.toFinset, 2 ≤ p) ∧
    (∀ p ∈ deficits.toFinset,
      ((r_num : ℚ) / (r_den : ℚ)) ^ (v_min p) ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M) := by
  unfold checkOmegaDeficits at hcheck
  rw [List.all_eq_true] at hcheck
  refine ⟨?_, ?_⟩
  · intro p hp
    have hmem := hcheck p (List.mem_toFinset.mp hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
    exact hmem.1
  · intro p hp
    have hmem := hcheck p (List.mem_toFinset.mp hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
    exact rat_pow_le_rat_euler_pow hmem.1 hr_den hmem.2

private lemma checkOmegaTargetNat_sound {E M r_num r_den : ℕ}
    {v_min : ℕ → ℕ} {S : List ℕ}
    (hS_nodup : S.Nodup)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hr_num : 0 < r_num)
    (hr_den : 0 < r_den)
    (hcheck : checkOmegaTargetNat E M r_num r_den v_min S = true) :
    ((r_num : ℚ) / (r_den : ℚ)) ^ E <
      (2 : ℚ) ^ M /
        (∏ p ∈ S.toFinset,
          (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((r_num : ℚ) / (r_den : ℚ)) ^ (v_min p))) := by
  unfold checkOmegaTargetNat at hcheck
  simp only [decide_eq_true_eq] at hcheck
  have hr_num_pos : (0 : ℚ) < (r_num : ℚ) := by exact_mod_cast hr_num
  have hr_den_pos : (0 : ℚ) < (r_den : ℚ) := by exact_mod_cast hr_den
  have hr_pos : (0 : ℚ) < (r_num : ℚ) / (r_den : ℚ) := div_pos hr_num_pos hr_den_pos
  have hP_num_eq : ((S.prod : ℕ) : ℚ) = ∏ p ∈ S.toFinset, (p : ℚ) := by
    have hmap : S.prod = (S.map id).prod := by simp
    rw [hmap, ← List.prod_toFinset id hS_nodup, Nat.cast_prod]
    simp
  have hP_den_eq : (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) =
      ∏ p ∈ S.toFinset, ((p : ℚ) - 1) := by
    rw [← List.prod_toFinset _ hS_nodup, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := hS_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hV_sum_eq : (S.map v_min).sum = ∑ p ∈ S.toFinset, v_min p := by
    rw [← List.sum_toFinset _ hS_nodup]
  have hP_num_pos : (0 : ℚ) < ((S.prod : ℕ) : ℚ) ^ M := by
    rw [hP_num_eq]
    exact pow_pos (Finset.prod_pos fun p hp =>
      by exact_mod_cast (show 0 < p by have := hS_ge2 p (List.mem_toFinset.mp hp); omega)) M
  have hP_den_pos : (0 : ℚ) < (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M := by
    rw [hP_den_eq]
    exact pow_pos (Finset.prod_pos fun p hp => by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p (List.mem_toFinset.mp hp)
      linarith) M
  have hprod_d :
      ∏ p ∈ S.toFinset,
          (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((r_num : ℚ) / (r_den : ℚ)) ^ (v_min p)) =
        (((S.prod : ℕ) : ℚ) ^ M * (r_den : ℚ) ^ ((S.map v_min).sum)) /
          ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
            (r_num : ℚ) ^ ((S.map v_min).sum)) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, div_pow, div_pow, ← hP_num_eq, ← hP_den_eq, ← hV_sum_eq]
    have h1 : (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M ≠ 0 := ne_of_gt hP_den_pos
    have h2 : (r_num : ℚ) ^ ((S.map v_min).sum) ≠ 0 := ne_of_gt (pow_pos hr_num_pos _)
    have h3 : (r_den : ℚ) ^ ((S.map v_min).sum) ≠ 0 := ne_of_gt (pow_pos hr_den_pos _)
    field_simp [h1, h2, h3]
  rw [hprod_d, div_pow]
  have hden_pos : (0 : ℚ) <
      (((S.prod : ℕ) : ℚ) ^ M * (r_den : ℚ) ^ ((S.map v_min).sum)) /
        ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
          (r_num : ℚ) ^ ((S.map v_min).sum)) :=
    div_pos (mul_pos hP_num_pos (pow_pos hr_den_pos _))
      (mul_pos hP_den_pos (pow_pos hr_num_pos _))
  rw [lt_div_iff₀ hden_pos]
  have hq :
      ((r_num ^ E * r_den ^ (S.map v_min).sum * S.prod ^ M : ℕ) : ℚ) <
        ((2 ^ M * r_den ^ E * r_num ^ (S.map v_min).sum *
          (S.map (fun p => p - 1)).prod ^ M : ℕ) : ℚ) := by
    exact_mod_cast hcheck
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
  have hden2_pos : (0 : ℚ) <
      (r_den : ℚ) ^ E *
        ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
          (r_num : ℚ) ^ ((S.map v_min).sum)) :=
    mul_pos (pow_pos hr_den_pos E) (mul_pos hP_den_pos (pow_pos hr_num_pos _))
  have hlhs_eq :
      (r_num : ℚ) ^ E / (r_den : ℚ) ^ E *
          (((S.prod : ℕ) : ℚ) ^ M * (r_den : ℚ) ^ ((S.map v_min).sum) /
            ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
              (r_num : ℚ) ^ ((S.map v_min).sum))) =
        ((r_num : ℚ) ^ E * (r_den : ℚ) ^ ((S.map v_min).sum) * ((S.prod : ℕ) : ℚ) ^ M) /
          ((r_den : ℚ) ^ E *
            ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
              (r_num : ℚ) ^ ((S.map v_min).sum))) := by
    ring
  rw [hlhs_eq, div_lt_iff₀ hden2_pos]
  linarith

/-- End-to-end pure-kernel certificate wrapper for `target ≤ Ω(N)` using `r = r_num / r_den`,
    an arbitrary sound floor `v_min`, optional `forced` list, `deficits` list, and an
    `excluded_branch` list of primes ruled out by the branch hypothesis (e.g. `[2, 3, 5]`). -/
theorem qpn_bigOmega_ge_of_cert {N M P_cut r_num r_den target : ℕ}
    {v_min : ℕ → ℕ} {forced deficits excluded_branch : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hr_den : 0 < r_den)
    (hr_gt : r_den < r_num)
    (hP_cut : 2 ≤ P_cut)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_forced_sub : ∀ p ∈ forced, p ∈ N.primeFactors)
    (h_excl_not_mem : ∀ p ∈ excluded_branch, p ∉ N.primeFactors)
    (h_nodup : (forced ++ deficits).Nodup)
    (h_cut : P_cut ^ M * r_den ^ 2 ≤ (P_cut - 1) ^ M * r_num ^ 2)
    (h_def : checkOmegaDeficits M r_num r_den v_min deficits = true)
    (h_nondef : checkOmegaNonDeficits P_cut M r_num r_den v_min
      (excluded_branch ++ forced ++ deficits) = true)
    (h_target : checkOmegaTargetNat (target - 1) M r_num r_den v_min
      (forced ++ deficits) = true) :
    target ≤ N.factorization.sum (fun _ k => k) := by
  have hr_one_lt : (1 : ℚ) < (r_num : ℚ) / (r_den : ℚ) := by
    rw [one_lt_div (by exact_mod_cast hr_den)]
    exact_mod_cast hr_gt
  have h_disj : Disjoint forced.toFinset deficits.toFinset := by
    rw [Finset.disjoint_left]
    intro p hpf hpd
    exact (List.nodup_append.mp h_nodup).2.2 p (List.mem_toFinset.mp hpf) p
      (List.mem_toFinset.mp hpd) rfl
  have h_forced_fin : forced.toFinset ⊆ N.primeFactors := by
    intro p hp
    exact h_forced_sub p (List.mem_toFinset.mp hp)
  have ⟨h_def_ge2, h_def_ge1⟩ := checkOmegaDeficits_sound hr_den h_def
  have h_S_ge2 : ∀ p ∈ forced ++ deficits, 2 ≤ p := by
    intro p hp
    rcases List.mem_append.mp hp with hpf | hpd
    · exact (Nat.prime_of_mem_primeFactors (h_forced_sub p hpf)).two_le
    · exact h_def_ge2 p (List.mem_toFinset.mpr hpd)
  have h_union : (forced ++ deficits).toFinset = forced.toFinset ∪ deficits.toFinset :=
    List.toFinset_append
  have h_target_q := checkOmegaTargetNat_sound h_nodup h_S_ge2 (by omega) hr_den h_target
  rw [h_union] at h_target_q
  exact qpn_bigOmega_ge_of_lagrangian h_qpn hM hr_one_lt hP_cut
    (rat_euler_pow_le_rat_pow hP_cut hr_den h_cut)
    hv_sound h_disj h_forced_fin h_def_ge2 h_def_ge1
    (fun p hp hlt hnf hnd => by
      have hnot_excl : p ∉ excluded_branch ++ forced ++ deficits := by
        simp only [List.mem_append, not_or]
        refine ⟨⟨fun h => h_excl_not_mem p h hp, ?_⟩, ?_⟩
        · intro h; exact hnf (List.mem_toFinset.mpr h)
        · intro h; exact hnd (List.mem_toFinset.mpr h)
      exact checkOmegaNonDeficits_sound hr_den h_nondef p
        (Nat.prime_of_mem_primeFactors hp) hlt hnot_excl)
    h_target_q

/-- Parity-sharpened end-to-end pure-kernel certificate wrapper for even `target ≤ Ω(N)`:
    uses `2 ∣ Ω(N)` so `checkOmegaTargetNat (target - 2) ...` suffices. -/
theorem qpn_bigOmega_ge_even_of_cert {N M P_cut r_num r_den target : ℕ}
    {v_min : ℕ → ℕ} {forced deficits excluded_branch : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (htarget_even : 2 ∣ target)
    (hM : 0 < M)
    (hr_den : 0 < r_den)
    (hr_gt : r_den < r_num)
    (hP_cut : 2 ≤ P_cut)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_forced_sub : ∀ p ∈ forced, p ∈ N.primeFactors)
    (h_excl_not_mem : ∀ p ∈ excluded_branch, p ∉ N.primeFactors)
    (h_nodup : (forced ++ deficits).Nodup)
    (h_cut : P_cut ^ M * r_den ^ 2 ≤ (P_cut - 1) ^ M * r_num ^ 2)
    (h_def : checkOmegaDeficits M r_num r_den v_min deficits = true)
    (h_nondef : checkOmegaNonDeficits P_cut M r_num r_den v_min
      (excluded_branch ++ forced ++ deficits) = true)
    (h_target : checkOmegaTargetNat (target - 2) M r_num r_den v_min
      (forced ++ deficits) = true) :
    target ≤ N.factorization.sum (fun _ k => k) := by
  have hr_one_lt : (1 : ℚ) < (r_num : ℚ) / (r_den : ℚ) := by
    rw [one_lt_div (by exact_mod_cast hr_den)]
    exact_mod_cast hr_gt
  have h_disj : Disjoint forced.toFinset deficits.toFinset := by
    rw [Finset.disjoint_left]
    intro p hpf hpd
    exact (List.nodup_append.mp h_nodup).2.2 p (List.mem_toFinset.mp hpf) p
      (List.mem_toFinset.mp hpd) rfl
  have h_forced_fin : forced.toFinset ⊆ N.primeFactors := by
    intro p hp
    exact h_forced_sub p (List.mem_toFinset.mp hp)
  have ⟨h_def_ge2, h_def_ge1⟩ := checkOmegaDeficits_sound hr_den h_def
  have h_S_ge2 : ∀ p ∈ forced ++ deficits, 2 ≤ p := by
    intro p hp
    rcases List.mem_append.mp hp with hpf | hpd
    · exact (Nat.prime_of_mem_primeFactors (h_forced_sub p hpf)).two_le
    · exact h_def_ge2 p (List.mem_toFinset.mpr hpd)
  have h_union : (forced ++ deficits).toFinset = forced.toFinset ∪ deficits.toFinset :=
    List.toFinset_append
  have h_target_q := checkOmegaTargetNat_sound h_nodup h_S_ge2 (by omega) hr_den h_target
  rw [h_union] at h_target_q
  exact qpn_bigOmega_ge_even_of_lagrangian h_qpn htarget_even hM hr_one_lt hP_cut
    (rat_euler_pow_le_rat_pow hP_cut hr_den h_cut)
    hv_sound h_disj h_forced_fin h_def_ge2 h_def_ge1
    (fun p hp hlt hnf hnd => by
      have hnot_excl : p ∉ excluded_branch ++ forced ++ deficits := by
        simp only [List.mem_append, not_or]
        refine ⟨⟨fun h => h_excl_not_mem p h hp, ?_⟩, ?_⟩
        · intro h; exact hnf (List.mem_toFinset.mpr h)
        · intro h; exact hnd (List.mem_toFinset.mpr h)
      exact checkOmegaNonDeficits_sound hr_den h_nondef p
        (Nat.prime_of_mem_primeFactors hp) hlt hnot_excl)
    h_target_q

/-! #### `τ(N)` Reflective Certificate Checkers -/

/-- Pure-kernel check that every prime `p < P_cut` not in `excluded` satisfies
    `(p / (p - 1))^M ≤ (v_min p + 1)^K`. -/
def checkTauNonDeficits (P_cut M K : ℕ) (v_min : ℕ → ℕ)
    (excluded : List ℕ) : Bool :=
  (List.range P_cut).all fun p =>
    !isPrimeCheck p || excluded.contains p ||
      decide (p ^ M ≤ (p - 1) ^ M * (v_min p + 1) ^ K)

/-- Pure-kernel check that every `p ∈ deficits` has `2 ≤ p` and
    `(v_min p + 1)^K ≤ (p / (p - 1))^M`. -/
def checkTauDeficits (M K : ℕ) (v_min : ℕ → ℕ) (deficits : List ℕ) : Bool :=
  deficits.all fun p =>
    decide (2 ≤ p) &&
      decide ((v_min p + 1) ^ K * (p - 1) ^ M ≤ p ^ M)

/-- Pure-kernel factored cleared-denominator check for
    `(target - 1)^K < 2^M / ∏_{p ∈ S} ((p/(p-1))^M / (v_min p + 1)^K)`.
    Factors `(∏ p)^M`, `(∏ (p - 1))^M`, and `(∏ (v_min p + 1))^K` so large-exponent
    checks (`M = 225`, `M = 89`, `K = 2`) verify rapidly in the Lean 4 kernel. -/
def checkTauTargetNat (target M K : ℕ) (v_min : ℕ → ℕ) (S : List ℕ) : Bool :=
  let P_num := S.prod
  let P_den := (S.map (fun p => p - 1)).prod
  let V_prod := (S.map (fun p => v_min p + 1)).prod
  decide ((target - 1) ^ K * P_num ^ M < 2 ^ M * P_den ^ M * V_prod ^ K)

private lemma checkTauNonDeficits_sound {P_cut M K : ℕ}
    {v_min : ℕ → ℕ} {excluded : List ℕ}
    (hcheck : checkTauNonDeficits P_cut M K v_min excluded = true) :
    ∀ p, p.Prime → p < P_cut → p ∉ excluded →
      ((p : ℚ) / ((p : ℚ) - 1)) ^ M ≤ ((v_min p + 1 : ℕ) : ℚ) ^ K := by
  intro p hp hlt hnot
  unfold checkTauNonDeficits at hcheck
  rw [List.all_eq_true] at hcheck
  have hmem := hcheck p (List.mem_range.mpr hlt)
  have hpc : isPrimeCheck p = true := isPrimeCheck_of_prime hp
  have hcont : excluded.contains p = false := by
    cases hc : excluded.contains p
    · rfl
    · exact absurd (List.elem_iff.mp hc) hnot
  simp only [hpc, Bool.not_true, Bool.false_or, hcont, decide_eq_true_eq] at hmem
  exact rat_euler_pow_le_nat_pow hp.two_le hmem

private lemma checkTauDeficits_sound {M K : ℕ}
    {v_min : ℕ → ℕ} {deficits : List ℕ}
    (hcheck : checkTauDeficits M K v_min deficits = true) :
    (∀ p ∈ deficits.toFinset, 2 ≤ p) ∧
    (∀ p ∈ deficits.toFinset,
      ((v_min p + 1 : ℕ) : ℚ) ^ K ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ M) := by
  unfold checkTauDeficits at hcheck
  rw [List.all_eq_true] at hcheck
  refine ⟨?_, ?_⟩
  · intro p hp
    have hmem := hcheck p (List.mem_toFinset.mp hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
    exact hmem.1
  · intro p hp
    have hmem := hcheck p (List.mem_toFinset.mp hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem
    exact nat_pow_le_rat_euler_pow hmem.1 hmem.2

private lemma checkTauTargetNat_sound {target M K : ℕ}
    {v_min : ℕ → ℕ} {S : List ℕ}
    (hS_nodup : S.Nodup)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hcheck : checkTauTargetNat target M K v_min S = true) :
    ((target - 1 : ℕ) : ℚ) ^ K <
      (2 : ℚ) ^ M /
        (∏ p ∈ S.toFinset,
          (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((v_min p + 1 : ℕ) : ℚ) ^ K)) := by
  unfold checkTauTargetNat at hcheck
  simp only [decide_eq_true_eq] at hcheck
  have hP_num_eq : ((S.prod : ℕ) : ℚ) = ∏ p ∈ S.toFinset, (p : ℚ) := by
    have hmap : S.prod = (S.map id).prod := by simp
    rw [hmap, ← List.prod_toFinset id hS_nodup, Nat.cast_prod]
    simp
  have hP_den_eq : (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) =
      ∏ p ∈ S.toFinset, ((p : ℚ) - 1) := by
    rw [← List.prod_toFinset _ hS_nodup, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := hS_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hV_prod_eq : (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) =
      ∏ p ∈ S.toFinset, ((v_min p + 1 : ℕ) : ℚ) := by
    rw [← List.prod_toFinset _ hS_nodup, Nat.cast_prod]
  have hP_num_pos : (0 : ℚ) < ((S.prod : ℕ) : ℚ) ^ M := by
    rw [hP_num_eq]
    exact pow_pos (Finset.prod_pos fun p hp =>
      by exact_mod_cast (show 0 < p by have := hS_ge2 p (List.mem_toFinset.mp hp); omega)) M
  have hP_den_pos : (0 : ℚ) < (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M := by
    rw [hP_den_eq]
    exact pow_pos (Finset.prod_pos fun p hp => by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p (List.mem_toFinset.mp hp)
      linarith) M
  have hV_prod_pos : (0 : ℚ) < (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K := by
    rw [hV_prod_eq]
    exact pow_pos (Finset.prod_pos fun p _ => by exact_mod_cast Nat.succ_pos (v_min p)) K
  have hprod_d :
      ∏ p ∈ S.toFinset,
          (((p : ℚ) / ((p : ℚ) - 1)) ^ M / ((v_min p + 1 : ℕ) : ℚ) ^ K) =
        ((S.prod : ℕ) : ℚ) ^ M /
          ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
            (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_pow,
        div_pow, ← hP_num_eq, ← hP_den_eq, ← hV_prod_eq]
    have h1 : (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M ≠ 0 := ne_of_gt hP_den_pos
    have h2 : (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K ≠ 0 := ne_of_gt hV_prod_pos
    field_simp [h1, h2]
  rw [hprod_d]
  have hden_pos : (0 : ℚ) <
      ((S.prod : ℕ) : ℚ) ^ M /
        ((((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
          (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K) :=
    div_pos hP_num_pos (mul_pos hP_den_pos hV_prod_pos)
  rw [lt_div_iff₀ hden_pos]
  have hq :
      (((target - 1) ^ K * S.prod ^ M : ℕ) : ℚ) <
        ((2 ^ M * (S.map (fun p => p - 1)).prod ^ M *
          (S.map (fun p => v_min p + 1)).prod ^ K : ℕ) : ℚ) := by
    exact_mod_cast hcheck
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
  have hden2_pos : (0 : ℚ) <
      (((S.map (fun p => p - 1)).prod : ℕ) : ℚ) ^ M *
        (((S.map (fun p => v_min p + 1)).prod : ℕ) : ℚ) ^ K :=
    mul_pos hP_den_pos hV_prod_pos
  rw [← mul_div_assoc, div_lt_iff₀ hden2_pos]
  linarith

/-- End-to-end pure-kernel certificate wrapper for `target ≤ τ(N)` using `(M, K)`,
    an arbitrary sound floor `v_min`, optional `forced` list, `deficits` list, and an
    `excluded_branch` list of primes ruled out by the branch hypothesis. -/
theorem qpn_tau_ge_of_cert {N M K P_cut target : ℕ}
    {v_min : ℕ → ℕ} {forced deficits excluded_branch : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hM : 0 < M)
    (hP_cut : 2 ≤ P_cut)
    (hv_sound : ∀ p ∈ N.primeFactors, v_min p ≤ N.factorization p)
    (h_forced_sub : ∀ p ∈ forced, p ∈ N.primeFactors)
    (h_excl_not_mem : ∀ p ∈ excluded_branch, p ∉ N.primeFactors)
    (h_nodup : (forced ++ deficits).Nodup)
    (h_cut : P_cut ^ M ≤ (P_cut - 1) ^ M * 3 ^ K)
    (h_def : checkTauDeficits M K v_min deficits = true)
    (h_nondef : checkTauNonDeficits P_cut M K v_min
      (excluded_branch ++ forced ++ deficits) = true)
    (h_target : checkTauTargetNat target M K v_min (forced ++ deficits) = true) :
    target ≤ N.divisors.card := by
  have h_disj : Disjoint forced.toFinset deficits.toFinset := by
    rw [Finset.disjoint_left]
    intro p hpf hpd
    exact (List.nodup_append.mp h_nodup).2.2 p (List.mem_toFinset.mp hpf) p
      (List.mem_toFinset.mp hpd) rfl
  have h_forced_fin : forced.toFinset ⊆ N.primeFactors := by
    intro p hp
    exact h_forced_sub p (List.mem_toFinset.mp hp)
  have ⟨h_def_ge2, h_def_ge1⟩ := checkTauDeficits_sound h_def
  have h_S_ge2 : ∀ p ∈ forced ++ deficits, 2 ≤ p := by
    intro p hp
    rcases List.mem_append.mp hp with hpf | hpd
    · exact (Nat.prime_of_mem_primeFactors (h_forced_sub p hpf)).two_le
    · exact h_def_ge2 p (List.mem_toFinset.mpr hpd)
  have h_union : (forced ++ deficits).toFinset = forced.toFinset ∪ deficits.toFinset :=
    List.toFinset_append
  have h_target_q := checkTauTargetNat_sound h_nodup h_S_ge2 h_target
  rw [h_union] at h_target_q
  exact qpn_tau_ge_of_lagrangian h_qpn hM hP_cut
    (rat_euler_pow_le_nat_pow hP_cut h_cut)
    hv_sound h_disj h_forced_fin h_def_ge2 h_def_ge1
    (fun p hp hlt hnf hnd => by
      have hnot_excl : p ∉ excluded_branch ++ forced ++ deficits := by
        simp only [List.mem_append, not_or]
        refine ⟨⟨fun h => h_excl_not_mem p h hp, ?_⟩, ?_⟩
        · intro h; exact hnf (List.mem_toFinset.mpr h)
        · intro h; exact hnd (List.mem_toFinset.mpr h)
      exact checkTauNonDeficits_sound h_nondef p
        (Nat.prime_of_mem_primeFactors hp) hlt hnot_excl)
    h_target_q

end UALBF.QPN.LagrangianMultiplicity
