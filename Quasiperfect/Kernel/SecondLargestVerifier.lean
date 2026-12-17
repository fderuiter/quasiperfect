import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.AbundancyBound
import Quasiperfect.Coprime3Omega9Cert
import Quasiperfect.HagisCohen
import Quasiperfect.HagisCohenCert
import Quasiperfect.Kernel.ReflectiveCertSoundness
import Quasiperfect.Kernel.SecondLargestCore
import Quasiperfect.Kernel.SmoothnessStraddleVerifier
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
import Quasiperfect.ValuationOrderCert
/-!
# Soundness Proof for the Pure-Kernel Second-Largest Prime Factor Verifier

Proves `verifySecondLargestBoundSharded_sound`, bridging the zero-Mathlib reflective
`Bool` checkers in `Quasiperfect.Kernel.SecondLargestCore` to unconditional lower
bounds on `P_2^+(N)` for every quasiperfect number `N`:

1. `abundancy_trap_small_cofactor`: for any quasiperfect `N` and prime `P ∈ N.primeFactors`
   with `97 ≤ P`, the small-prime cofactor `N_small = prodPow N (N.primeFactors.erase P)`
   satisfies `192 * N_small < 97 * σ(N_small)` and `σ(N_small) < 2 * N_small`.
2. `p_interval_trap`: whenever `1 < lN / lD ≤ σ(N_small) / N_small ≤ uN / uD < 2` with
   `lD ≤ N_small`, `P` is trapped in `[max 97 (lN / (2 * lD - lN) + 1), (2 * uD - 1) / (2 * uD - uN)]`.
3. `verifySecondLargestBoundSharded_sound`: if the pool, prefix skeleton, and all shards
   pass pure-kernel verification, then every quasiperfect `N` with `P ∈ N.primeFactors`
   and `97 ≤ P` has another prime factor `p ∈ N.primeFactors.erase P` with `B ≤ p`.

Zero `sorry`, zero custom `axiom`, and zero `native_decide`.
-/

namespace UALBF.QPN.SecondLargest

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite BTree prodList prodPredList lookupBTree
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen hiding BTree prodList prodPredList lookupBTree Entry ValidEntries updateEntry lDenOf lNumOf uDenOf uNumOf
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ReflectiveCertSoundness hiding ValidEntries
open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.Valuation

/-! ### Part 1: Cofactor Split, Two-Sided `(192/97, 2)` Trap, and Finite `P`-Interval Trap -/

private lemma sdiff_erase_eq_singleton {S : Finset ℕ} {P : ℕ} (hP : P ∈ S) :
    S \ S.erase P = {P} := by
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hnot⟩
    by_contra hne
    exact hnot ⟨hne, hq⟩
  · rintro rfl
    exact ⟨hP, fun h => h.1 rfl⟩

lemma prodPow_split_erase {N P : ℕ} (hN : N ≠ 0) (hP : P ∈ N.primeFactors) :
    N = prodPow N (N.primeFactors.erase P) * P ^ N.factorization P := by
  have hsub : N.primeFactors.erase P ⊆ N.primeFactors := Finset.erase_subset P _
  have h := prodPow_split hN hsub
  rw [sdiff_erase_eq_singleton hP] at h
  simpa [prodPow] using h

lemma sigma_split_erase {N P : ℕ} (hN : N ≠ 0) (hP : P ∈ N.primeFactors) :
    sigma N = prodSigma N (N.primeFactors.erase P) * sigma (P ^ N.factorization P) := by
  have hsub : N.primeFactors.erase P ⊆ N.primeFactors := Finset.erase_subset P _
  have h := sigma_split hN hsub
  rw [sdiff_erase_eq_singleton hP] at h
  simpa [prodSigma] using h

private lemma sigma_prime_pow_ge_three_terms {P a : ℕ} (hP : P.Prime) (ha : 2 ≤ a) :
    P ^ (a - 2) + P ^ (a - 1) + P ^ a ≤ sigma (P ^ a) := by
  rw [sigma_pp_eq_geom hP]
  have hsub : ({a - 2, a - 1, a} : Finset ℕ) ⊆ Finset.range (a + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun i => P ^ i) hsub
  have h1 : a - 2 ∉ ({a - 1, a} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : a - 1 ∉ ({a} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hle
  linarith

private lemma self_le_sigma {m : ℕ} (hm : m ≠ 0) : m ≤ sigma m := by
  unfold sigma
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl m, hm⟩)

private lemma prodPow_le_prodSigma (N : ℕ) (T : Finset ℕ) (hT : T ⊆ N.primeFactors) :
    prodPow N T ≤ prodSigma N T := by
  simp only [prodPow, prodSigma]
  apply Finset.prod_le_prod'
  intro q hq
  have hq_ne : q ^ N.factorization q ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hq)).ne_zero
  exact self_le_sigma hq_ne

/-- Two-sided abundancy trap for the small-prime cofactor `N_small` of a quasiperfect `N`
    after stripping a prime factor `P ≥ 97`:
    `192 / 97 < σ(N_small) / N_small < 2`. -/
theorem abundancy_trap_small_cofactor {N P : ℕ} (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors) (hP_ge : 97 ≤ P) :
    192 * prodPow N (N.primeFactors.erase P) < 97 * prodSigma N (N.primeFactors.erase P) ∧
    prodSigma N (N.primeFactors.erase P) < 2 * prodPow N (N.primeFactors.erase P) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have ha_ge2 : 2 ≤ N.factorization P := qpn_factorization_ge_two h_qpn hP
  have hN_eq := prodPow_split_erase hN_ne hP
  have hS_eq := sigma_split_erase hN_ne hP
  rw [h_qpn.2] at hS_eq
  set N_s := prodPow N (N.primeFactors.erase P)
  set S_s := prodSigma N (N.primeFactors.erase P)
  set a := N.factorization P
  have hNs_pos : 0 < N_s := prodPow_pos _ (Finset.erase_subset P _)
  have hsigP_ge : P ^ (a - 2) + P ^ (a - 1) + P ^ a ≤ sigma (P ^ a) :=
    sigma_prime_pow_ge_three_terms hP_prime ha_ge2
  have hPa_pos : 0 < P ^ (a - 2) := Nat.pow_pos hP_prime.pos
  have hsigP_gt : P ^ a + 1 ≤ sigma (P ^ a) := by omega
  have hsigP_pos : 0 < sigma (P ^ a) := by omega
  constructor
  · -- Lower bound: 192 * N_s < 97 * S_s
    have heuler : sigma (P ^ a) * (P - 1) < P ^ a * P := sigma_pp_lt_euler hP_prime
    have h96_97 : 96 * P ≤ 97 * (P - 1) := by omega
    have hstep1 : 96 * P * sigma (P ^ a) < 97 * P * P ^ a := by
      calc 96 * P * sigma (P ^ a)
          ≤ 97 * (P - 1) * sigma (P ^ a) := Nat.mul_le_mul_right _ h96_97
        _ = 97 * (sigma (P ^ a) * (P - 1)) := by ring
        _ < 97 * (P ^ a * P) := Nat.mul_lt_mul_of_pos_left heuler (by decide)
        _ = 97 * P * P ^ a := by ring
    have h96_lt : 96 * sigma (P ^ a) < 97 * P ^ a := by
      have hP_pos : 0 < P := hP_prime.pos
      nlinarith
    have hmul : 192 * N_s * sigma (P ^ a) < 97 * S_s * sigma (P ^ a) := by
      calc 192 * N_s * sigma (P ^ a)
          = 2 * N_s * (96 * sigma (P ^ a)) := by ring
        _ < 2 * N_s * (97 * P ^ a) := Nat.mul_lt_mul_of_pos_left h96_lt (by omega)
        _ = 97 * (2 * (N_s * P ^ a)) := by ring
        _ = 97 * (2 * N) := by rw [← hN_eq]
        _ < 97 * (2 * N + 1) := by omega
        _ = 97 * (S_s * sigma (P ^ a)) := by rw [hS_eq]
        _ = 97 * S_s * sigma (P ^ a) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  · -- Upper bound: S_s < 2 * N_s
    by_contra hge
    have h2 : 2 * N_s ≤ S_s := by omega
    have hbig : 2 * N + 2 ≤ 2 * N + 1 := by
      calc 2 * N + 2
          ≤ 2 * N + 2 * N_s := by omega
        _ = 2 * (N_s * P ^ a) + 2 * N_s := by rw [← hN_eq]
        _ = 2 * N_s * (P ^ a + 1) := by ring
        _ ≤ S_s * sigma (P ^ a) := Nat.mul_le_mul h2 hsigP_gt
        _ = 2 * N + 1 := hS_eq.symm
    omega

/-- Exact finite `P`-interval trapping lemma: given rational bounds
    `1 < lN / lD ≤ σ(N_small) / N_small ≤ uN / uD < 2`,
    any prime factor `P ≥ 97` of `N` satisfies
    `max 97 (lN / (2 * lD - lN) + 1) ≤ P ≤ (2 * uD - 1) / (2 * uD - uN)`. -/
theorem p_interval_trap {N P lN lD uN uD : ℕ} (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors) (hP_ge : 97 ≤ P)
    (hl_bound : lN * prodPow N (N.primeFactors.erase P) ≤
      lD * prodSigma N (N.primeFactors.erase P))
    (hl_gt : lD < lN) (hl_lt : lN < 2 * lD)
    (hu_pos : 0 < uD)
    (hu_bound : prodSigma N (N.primeFactors.erase P) * uD ≤
      prodPow N (N.primeFactors.erase P) * uN)
    (hu_lt : uN < 2 * uD) :
    max 97 (lN / (2 * lD - lN) + 1) ≤ P ∧ P ≤ (2 * uD - 1) / (2 * uD - uN) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have ha_ge2 : 2 ≤ N.factorization P := qpn_factorization_ge_two h_qpn hP
  have hN_eq := prodPow_split_erase hN_ne hP
  have hS_eq := sigma_split_erase hN_ne hP
  rw [h_qpn.2] at hS_eq
  set N_s := prodPow N (N.primeFactors.erase P)
  set S_s := prodSigma N (N.primeFactors.erase P)
  set a := N.factorization P
  have hNs_pos : 0 < N_s := prodPow_pos _ (Finset.erase_subset P _)
  constructor
  · -- Lower bound: max 97 (lN / (2 * lD - lN) + 1) ≤ P
    apply max_le hP_ge
    have hsigP_ge := sigma_prime_pow_ge_three_terms hP_prime ha_ge2
    have hstep1 : lN * N_s * (P ^ (a - 2) + P ^ (a - 1) + P ^ a) ≤ 2 * lD * N_s * P ^ a + lD := by
      calc lN * N_s * (P ^ (a - 2) + P ^ (a - 1) + P ^ a)
          ≤ lN * N_s * sigma (P ^ a) := Nat.mul_le_mul_left _ hsigP_ge
        _ ≤ lD * S_s * sigma (P ^ a) := Nat.mul_le_mul_right _ hl_bound
        _ = lD * (S_s * sigma (P ^ a)) := by ring
        _ = lD * (2 * N + 1) := by rw [← hS_eq]
        _ = lD * (2 * (N_s * P ^ a) + 1) := by rw [hN_eq]
        _ = 2 * lD * N_s * P ^ a + lD := by ring
    have hPa2_pos : 1 ≤ P ^ (a - 2) := Nat.one_le_pow _ _ hP_prime.pos
    have hrem : lD < lN * N_s * P ^ (a - 2) := by
      calc lD < lN := hl_gt
        _ = lN * 1 * 1 := by ring
        _ ≤ lN * N_s * P ^ (a - 2) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hNs_pos) hPa2_pos
    have hPa_eq : P ^ a = P * P ^ (a - 1) := by
      have ha1 : a = (a - 1) + 1 := by omega
      conv_lhs => rw [ha1, pow_succ, mul_comm]
    have hNsPa1_pos : 0 < N_s * P ^ (a - 1) := Nat.mul_pos hNs_pos (Nat.pow_pos hP_prime.pos)
    have hstrict : lN * (1 + P) * (N_s * P ^ (a - 1)) < 2 * lD * P * (N_s * P ^ (a - 1)) := by
      have h1 : lN * N_s * (P ^ (a - 1) + P ^ a) < 2 * lD * N_s * P ^ a := by
        have hring : lN * N_s * (P ^ (a - 2) + P ^ (a - 1) + P ^ a) =
            lN * N_s * P ^ (a - 2) + lN * N_s * (P ^ (a - 1) + P ^ a) := by ring
        omega
      rw [hPa_eq] at h1
      calc lN * (1 + P) * (N_s * P ^ (a - 1))
          = lN * N_s * (P ^ (a - 1) + P * P ^ (a - 1)) := by ring
        _ < 2 * lD * N_s * (P * P ^ (a - 1)) := h1
        _ = 2 * lD * P * (N_s * P ^ (a - 1)) := by ring
    have hlin : lN * (1 + P) < 2 * lD * P := Nat.lt_of_mul_lt_mul_right hstrict
    have hd_pos : 0 < 2 * lD - lN := by omega
    have hmul_lt : lN < P * (2 * lD - lN) := by
      have hsub : P * (2 * lD - lN) + lN * P = 2 * lD * P := by
        rw [Nat.mul_sub_left_distrib]
        have hle : P * lN ≤ P * (2 * lD) := Nat.mul_le_mul_left P (by omega)
        have hring : P * lN = lN * P := mul_comm _ _
        have hring2 : P * (2 * lD) = 2 * lD * P := by ring
        omega
      nlinarith
    have hdiv_lt : lN / (2 * lD - lN) < P := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]
      exact hmul_lt
    omega
  · -- Upper bound: P ≤ (2 * uD - 1) / (2 * uD - uN)
    have heuler : sigma (P ^ a) * (P - 1) < P ^ a * P := sigma_pp_lt_euler hP_prime
    have hS_pos : 0 < S_s :=
      lt_of_lt_of_le hNs_pos (prodPow_le_prodSigma N _ (Finset.erase_subset P _))
    have hcomb : (2 * N + 1) * (uD * (P - 1)) < N * (uN * P) := by
      have h1 : S_s * uD * (sigma (P ^ a) * (P - 1)) < S_s * uD * (P ^ a * P) :=
        Nat.mul_lt_mul_of_pos_left heuler (Nat.mul_pos hS_pos hu_pos)
      have h2 : S_s * uD * (P ^ a * P) ≤ N_s * uN * (P ^ a * P) :=
        Nat.mul_le_mul_right _ hu_bound
      calc (2 * N + 1) * (uD * (P - 1))
          = S_s * sigma (P ^ a) * (uD * (P - 1)) := by rw [hS_eq]
        _ = S_s * uD * (sigma (P ^ a) * (P - 1)) := by ring
        _ < S_s * uD * (P ^ a * P) := h1
        _ ≤ N_s * uN * (P ^ a * P) := h2
        _ = (N_s * P ^ a) * (uN * P) := by ring
        _ = N * (uN * P) := by rw [← hN_eq]
    have h2u_lt : 2 * uD * (P - 1) < uN * P := by
      have hN_pos : 0 < N := h_qpn.1
      have h1 : N * (2 * uD * (P - 1)) < N * (uN * P) := by
        calc N * (2 * uD * (P - 1))
            = 2 * N * (uD * (P - 1)) := by ring
          _ ≤ (2 * N + 1) * (uD * (P - 1)) := Nat.mul_le_mul_right _ (by omega)
          _ < N * (uN * P) := hcomb
      exact Nat.lt_of_mul_lt_mul_left h1
    have hd_pos : 0 < 2 * uD - uN := by omega
    have hmul_le : P * (2 * uD - uN) ≤ 2 * uD - 1 := by
      have hsub : P * (2 * uD - uN) + uN * P = 2 * uD * P := by
        rw [Nat.mul_sub_left_distrib]
        have hle : P * uN ≤ P * (2 * uD) := Nat.mul_le_mul_left P (by omega)
        have hring : P * uN = uN * P := mul_comm _ _
        have hring2 : P * (2 * uD) = 2 * uD * P := by ring
        omega
      have h2uP : 2 * uD * (P - 1) + 2 * uD = 2 * uD * P := by
        have hP1 : 1 ≤ P := by omega
        have hle : 2 * uD ≤ 2 * uD * P := Nat.le_mul_of_pos_right (2 * uD) (by omega)
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel hle]
      have hlt_2uD : P * (2 * uD - uN) < 2 * uD := by linarith
      omega
    exact (Nat.le_div_iff_mul_le hd_pos).mpr hmul_le

/-! ### Part 2: Finite `P`-Interval & `SecondLargestTree` Soundness -/

private lemma checkPCandidate_sound {N P fuel : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {c : PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors.erase P)
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors.erase P)
    (hc : checkPCandidate has3 chosen entries fuel P c = true) :
    False := by
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  cases c with
  | composite d =>
    unfold checkPCandidate at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq] at hc
    have hdvd : d ∣ P := Nat.dvd_of_mod_eq_zero hc.2
    rcases hP_prime.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  | primeRefute eP wits tree =>
    unfold checkPCandidate at hc
    simp only [Bool.and_eq_true] at hc
    have hS_all : ∀ q ∈ P :: chosen, q ∈ N.primeFactors := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hP
      · exact Finset.mem_of_mem_erase (hchosen_pf q hq')
    obtain ⟨hbase_le, hbase_ev⟩ := minExpFor_sound h_qpn hP h3
    obtain ⟨heP_le, heP_ev⟩ :=
      checkExpGap_sound h_qpn hP hbase_ev hbase_le h3 hS_all hc.1.2
    have hP_not_map : P ∉ entries.map (·.p) := by
      intro hmem
      have hfin : P ∈ (entries.map (·.p)).toFinset := List.mem_toFinset.mpr hmem
      rw [hfull] at hfin
      exact (Finset.mem_erase.mp hfin).1 rfl
    have hv' : ValidEntries N ({ p := P, e := eP, fixed := false } :: entries) := {
      nodup := List.nodup_cons.mpr ⟨hP_not_map, hv.nodup⟩
      mem_pf := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact hP
        · exact hv.mem_pf ent hent'
      exp_le := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP_le
        · exact hv.exp_le ent hent'
      exp_even := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP_ev
        · exact hv.exp_even ent hent'
      fixed_eq := fun ent hent hfix => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · cases hfix
        · exact hv.fixed_eq ent hent' hfix
    }
    have hfull' : (({ p := P, e := eP, fixed := false } :: entries).map (·.p)).toFinset =
        N.primeFactors := by
      simp only [List.map_cons, List.toFinset_cons, hfull, Finset.insert_erase hP]
    exact checkStraddle_sound h_qpn h3 hS_all hv' hfull' hc.2

private lemma checkPInterval_sound {N P fuel cur pHi : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {cands : List PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors.erase P)
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors.erase P)
    (hcur_odd : cur % 2 = 1)
    (hcur_le : cur ≤ P) (hP_le : P ≤ pHi)
    (hcheck : checkPInterval has3 chosen entries fuel cur pHi cands = true) :
    False := by
  have hP_odd : P % 2 = 1 := qpn_prime_odd h_qpn hP
  induction cands generalizing cur with
  | nil =>
    unfold checkPInterval at hcheck
    have hlt : pHi < cur := Nat.blt_eq.mp hcheck
    omega
  | cons c cs ih =>
    unfold checkPInterval at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hcheck
    by_cases hEq : P = cur
    · subst hEq
      exact checkPCandidate_sound h_qpn hP h3 hchosen_pf hv hfull hcheck.1.2
    · exact ih (by omega) (by omega) hcheck.2

private lemma checkSecondLargestTree_sound {N P fuel : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {t : SecondLargestTree}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hP_ge : 97 ≤ P)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors.erase P)
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors.erase P)
    (hcheck : checkSecondLargestTree has3 chosen entries fuel t = true) :
    False := by
  have htrap := abundancy_trap_small_cofactor h_qpn hP hP_ge
  have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
    Finset.mem_of_mem_erase (hchosen_pf q hq)
  induction fuel generalizing entries t with
  | zero => simp [checkSecondLargestTree] at hcheck
  | succ fuel ih =>
    cases t with
    | starve =>
      unfold checkSecondLargestTree at hcheck
      rw [uNumOfFast_eq hv] at hcheck
      simp only [Nat.ble_eq, nat_mul_eq] at hcheck
      have hle := prodSigma_uDenOf_le hv
      rw [hfull] at hle
      have hpos : 0 < uDenOf entries := uDenOf_pos hv
      have h1 : 97 * prodSigma N (N.primeFactors.erase P) * uDenOf entries ≤
          192 * prodPow N (N.primeFactors.erase P) * uDenOf entries := by
        calc 97 * prodSigma N (N.primeFactors.erase P) * uDenOf entries
            = 97 * (prodSigma N (N.primeFactors.erase P) * uDenOf entries) := by ring
          _ ≤ 97 * (prodPow N (N.primeFactors.erase P) * uNumOf entries) :=
              Nat.mul_le_mul_left 97 hle
          _ = prodPow N (N.primeFactors.erase P) * (97 * uNumOf entries) := by ring
          _ ≤ prodPow N (N.primeFactors.erase P) * (192 * uDenOf entries) :=
              Nat.mul_le_mul_left _ hcheck
          _ = 192 * prodPow N (N.primeFactors.erase P) * uDenOf entries := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hpos
      omega
    | overflow =>
      unfold checkSecondLargestTree at hcheck
      rw [lNumOfFast_eq hv] at hcheck
      simp only [Nat.ble_eq, nat_mul_eq] at hcheck
      have hlo := lNumOf_lDenOf_le hv
      rw [hfull] at hlo
      have hlD_pos : 0 < lDenOf entries :=
        (ReflectiveCertSoundness.validEntries_bounds hv.toShared).1
      have h1 : 2 * prodPow N (N.primeFactors.erase P) * lDenOf entries ≤
          prodSigma N (N.primeFactors.erase P) * lDenOf entries := by
        calc 2 * prodPow N (N.primeFactors.erase P) * lDenOf entries
            = (2 * lDenOf entries) * prodPow N (N.primeFactors.erase P) := by ring
          _ ≤ lNumOf entries * prodPow N (N.primeFactors.erase P) :=
              Nat.mul_le_mul_right _ hcheck
          _ ≤ lDenOf entries * prodSigma N (N.primeFactors.erase P) := hlo
          _ = prodSigma N (N.primeFactors.erase P) * lDenOf entries := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hlD_pos
      omega
    | pInterval pCands =>
      unfold checkSecondLargestTree at hcheck
      dsimp only at hcheck
      rw [lNumOfFast_eq hv, uNumOfFast_eq hv] at hcheck
      simp only [Bool.and_eq_true, Nat.blt_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq] at hcheck
      have hlo := lNumOf_lDenOf_le hv
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hlo hu
      obtain ⟨hP_lo, hP_hi⟩ := p_interval_trap h_qpn hP hP_ge hlo
        hcheck.1.1.1 hcheck.1.1.2 (uDenOf_pos hv) hu hcheck.1.2
      have hP_odd : P % 2 = 1 := qpn_prime_odd h_qpn hP
      set pLoRaw := lNumOf entries / (2 * lDenOf entries - lNumOf entries) + 1
      set pLo := cond (Nat.ble 97 pLoRaw) pLoRaw 97
      set pHi := (2 * uDenOf entries - 1) / (2 * uDenOf entries - uNumOf entries)
      set startOdd := cond (Nat.beq (Nat.mod pLo 2) 0) (pLo + 1) pLo
      have hpLo_eq : pLo = max 97 pLoRaw := by
        dsimp only [pLo]
        cases hble : Nat.ble 97 pLoRaw with
        | true =>
          have h97 : 97 ≤ pLoRaw := Nat.ble_eq.mp hble
          simp only [cond_true]
          exact (max_eq_right h97).symm
        | false =>
          have h97 : ¬ (97 ≤ pLoRaw) := by
            intro h; have := Nat.ble_eq.mpr h; rw [this] at hble; cases hble
          simp only [cond_false]
          exact (max_eq_left (by omega)).symm
      have hpLo_le : pLo ≤ P := by rw [hpLo_eq]; exact hP_lo
      have hstart_odd : startOdd % 2 = 1 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod pLo 2) 0 with
        | true =>
          have hm0 : pLo % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          have hm1 : pLo % 2 ≠ 0 := by
            intro h; have := Nat.beq_eq.mpr h; rw [nat_mod_eq] at hm; rw [this] at hm; cases hm
          simp only [cond_false]; omega
      have hstart_le : startOdd ≤ P := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod pLo 2) 0 with
        | true =>
          have hm0 : pLo % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          simp only [cond_false]; exact hpLo_le
      exact checkPInterval_sound h_qpn hP h3 hchosen_pf hv hfull hstart_odd hstart_le hP_hi hcheck.2
    | split idx nextE gapWits loFixed hiGe =>
      unfold checkSecondLargestTree at hcheck
      cases hget : getEntry? idx entries with
      | none => rw [hget] at hcheck; cases hcheck
      | some ent =>
        rw [hget] at hcheck
        cases hfix : ent.fixed with
        | true => simp [hfix] at hcheck
        | false =>
          simp only [hfix, cond_false, Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at hcheck
          have hent_mem : ent ∈ entries := getEntry_mem hget
          have hent_pf : ent.p ∈ N.primeFactors := hv.mem_pf ent hent_mem
          have hent_le : ent.e ≤ N.factorization ent.p := hv.exp_le ent hent_mem
          have hent_even : 2 ∣ ent.e := hv.exp_even ent hent_mem
          by_cases hEq : N.factorization ent.p = ent.e
          · have hv_lo := validEntries_updateEntry (f' := true) hv hget hent_le hent_even (fun _ => hEq)
            have hfull_lo : (updateEntry idx ent.e true entries |>.map (·.p)).toFinset =
                N.primeFactors.erase P := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_lo hfull_lo hcheck.1.2
          · obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn ent.p
            obtain ⟨c, hc⟩ := hent_even
            have hnext_le : ent.e + 2 ≤ N.factorization ent.p := by omega
            have hnext_even : 2 ∣ ent.e + 2 := ⟨c + 1, by omega⟩
            obtain ⟨hge_next, heven_next⟩ :=
              checkExpGap_sound h_qpn hent_pf hnext_even hnext_le h3 hchosen_pf_full hcheck.1.1.2
            have hv_hi := validEntries_updateEntry (f' := false) hv hget hge_next heven_next
              (fun h => by cases h)
            have hfull_hi : (updateEntry idx nextE false entries |>.map (·.p)).toFinset =
                N.primeFactors.erase P := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2

/-! ### Part 3: DFS & Skeleton Soundness for `N_small` -/

private structure ValidSLState (N P : ℕ)
    (rest : List ℕ) (sufNum sufDen remLen : ℕ) (chosen : List ℕ)
    (has3 has5 v3Fixed4 v7Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen : ℕ) : Prop where
  rest_nd : rest.Nodup
  rest_pw : rest.Pairwise (· < ·)
  chosen_nd : chosen.Nodup
  chosen_lt_rest : ∀ c ∈ chosen, ∀ r ∈ rest, c < r
  disj : ∀ p ∈ rest, p ∉ chosen
  rest_pr : ∀ p ∈ rest, p.Prime
  chosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors.erase P
  cov : ∀ p ∈ N.primeFactors.erase P, p ∈ chosen ∨ p ∈ rest
  has3_iff : has3 = true ↔ 3 ∈ chosen
  has5_iff : has5 = true ↔ 5 ∈ chosen
  v3_spec : 3 ∈ chosen → (v3Fixed4 = true → N.factorization 3 = 4) ∧
                         (v3Fixed4 = false → 12 ≤ N.factorization 3)
  v7_spec : 7 ∈ chosen → has3 = false → (v7Fixed2 = true → N.factorization 7 = 2) ∧
                                        (v7Fixed2 = false → 4 ≤ N.factorization 7)
  v3f_has3 : v3Fixed4 = true → 3 ∈ chosen
  v7f_has7 : v7Fixed2 = true → 7 ∈ chosen ∧ has3 = false
  count_eq : count = chosen.length
  eNum_eq : eNum = prodList chosen
  eDen_eq : eDen = prodPredList chosen
  sufNum_eq : sufNum = prodList rest
  sufDen_eq : sufDen = prodPredList rest
  remLen_eq : remLen = rest.length
  uDen_pos : 0 < uDen
  u_bound : prodSigma N chosen.toFinset * uDen ≤ prodPow N chosen.toFinset * uNum
  lDen_pos : 0 < lDen
  l_bound : lNum * prodPow N chosen.toFinset ≤ lDen * prodSigma N chosen.toFinset

private lemma sl_euler_floor_contra {N P uNum uDen : ℕ} {chosen rest : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hP_ge : 97 ≤ P)
    (hrest_nd : rest.Nodup)
    (hrest_pr : ∀ p ∈ rest, p.Prime)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors.erase P)
    (hcov : ∀ p ∈ N.primeFactors.erase P, p ∈ chosen ∨ p ∈ rest)
    (hu_pos : 0 < uDen)
    (hu_bound : prodSigma N chosen.toFinset * uDen ≤ prodPow N chosen.toFinset * uNum)
    (hfloor : 97 * (uNum * prodList rest) ≤ 192 * (uDen * prodPredList rest)) :
    False := by
  set S := N.primeFactors.erase P
  have hsub_c : chosen.toFinset ⊆ S := fun p hp =>
    hchosen_pf p (List.mem_toFinset.mp hp)
  have hsub_r : S \ chosen.toFinset ⊆ rest.toFinset := by
    intro p hp
    rw [Finset.mem_sdiff, List.mem_toFinset] at hp
    rw [List.mem_toFinset]
    exact (hcov p hp.1).resolve_left hp.2
  have htail_euler :
      prodSigma N (S \ chosen.toFinset) * prodPredList rest ≤
      prodPow N (S \ chosen.toFinset) * prodList rest := by
    rw [prodList_eq_finset hrest_nd, prodPredList_eq_finset hrest_nd]
    have h1 : prodSigma N (S \ chosen.toFinset) * (∏ p ∈ S \ chosen.toFinset, (p - 1)) ≤
        prodPow N (S \ chosen.toFinset) * (∏ p ∈ S \ chosen.toFinset, p) := by
      have hsub_pf : S \ chosen.toFinset ⊆ N.primeFactors :=
        Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset P _)
      simp only [prodSigma, prodPow, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod'
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub_pf hp)
      exact le_of_lt (sigma_pp_lt_euler hp_prime)
    have h2 : (∏ p ∈ rest.toFinset \ (S \ chosen.toFinset), (p - 1)) ≤
        (∏ p ∈ rest.toFinset \ (S \ chosen.toFinset), p) := by
      apply Finset.prod_le_prod'
      intro p _
      omega
    rw [← Finset.prod_sdiff hsub_r, ← Finset.prod_sdiff hsub_r]
    have hmul := Nat.mul_le_mul h1 h2
    linarith
  have hS_pow : prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset) = prodPow N S := by
    simp only [prodPow]
    rw [mul_comm, Finset.prod_sdiff hsub_c]
  have hS_sig : prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset) = prodSigma N S := by
    simp only [prodSigma]
    rw [mul_comm, Finset.prod_sdiff hsub_c]
  have hcomb : prodSigma N S * (uDen * prodPredList rest) ≤
      prodPow N S * (uNum * prodList rest) := by
    have hmul := Nat.mul_le_mul hu_bound htail_euler
    calc prodSigma N S * (uDen * prodPredList rest)
        = (prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset)) *
          (uDen * prodPredList rest) := by rw [← hS_sig]
      _ = (prodSigma N chosen.toFinset * uDen) *
          (prodSigma N (S \ chosen.toFinset) * prodPredList rest) := by ring
      _ ≤ (prodPow N chosen.toFinset * uNum) *
          (prodPow N (S \ chosen.toFinset) * prodList rest) := hmul
      _ = (prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset)) *
          (uNum * prodList rest) := by ring
      _ = prodPow N S * (uNum * prodList rest) := by rw [hS_pow]
  have htrap := (abundancy_trap_small_cofactor h_qpn hP hP_ge).1
  have hpos : 0 < uDen * prodPredList rest :=
    Nat.mul_pos hu_pos (NumberTheory.ReflectivePrimitives.prodPredList_pos (fun q hq => (hrest_pr q hq).two_le))
  have hle : 97 * prodSigma N S * (uDen * prodPredList rest) ≤
      192 * prodPow N S * (uDen * prodPredList rest) := by
    calc 97 * prodSigma N S * (uDen * prodPredList rest)
        = 97 * (prodSigma N S * (uDen * prodPredList rest)) := by ring
      _ ≤ 97 * (prodPow N S * (uNum * prodList rest)) := Nat.mul_le_mul_left 97 hcomb
      _ = prodPow N S * (97 * (uNum * prodList rest)) := by ring
      _ ≤ prodPow N S * (192 * (uDen * prodPredList rest)) := Nat.mul_le_mul_left _ hfloor
      _ = 192 * prodPow N S * (uDen * prodPredList rest) := by ring
  have hfinal := Nat.le_of_mul_le_mul_right hle hpos
  dsimp only [S] at hfinal
  omega

private lemma sl_early_overflow_contra {N P lNum lDen : ℕ} {chosen : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hP_ge : 97 ≤ P)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors.erase P)
    (hlD_pos : 0 < lDen)
    (hl_bound : lNum * prodPow N chosen.toFinset ≤ lDen * prodSigma N chosen.toFinset)
    (hovf : isSmallCofactorOverflow lNum lDen = true) :
    False := by
  unfold isSmallCofactorOverflow at hovf
  simp only [Nat.ble_eq, nat_mul_eq] at hovf
  set S := N.primeFactors.erase P
  have hsub : chosen.toFinset ⊆ S := fun p hp => hchosen_pf p (List.mem_toFinset.mp hp)
  have hS_pow : prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset) = prodPow N S := by
    simp only [prodPow]; rw [mul_comm, Finset.prod_sdiff hsub]
  have hS_sig : prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset) = prodSigma N S := by
    simp only [prodSigma]; rw [mul_comm, Finset.prod_sdiff hsub]
  have htail_ge : prodPow N (S \ chosen.toFinset) ≤ prodSigma N (S \ chosen.toFinset) :=
    prodPow_le_prodSigma N _ (Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset P _))
  have h2_le : 2 * prodPow N S * lDen ≤ prodSigma N S * lDen := by
    calc 2 * prodPow N S * lDen
        = (2 * lDen) * prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset) := by
            rw [← hS_pow]; ring
      _ ≤ lNum * prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hovf)
      _ ≤ lDen * prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset) :=
          Nat.mul_le_mul hl_bound htail_ge
      _ = (prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset)) * lDen := by ring
      _ = prodSigma N S * lDen := by rw [hS_sig]
  have hfinal := Nat.le_of_mul_le_mul_right h2_le hlD_pos
  have htrap := (abundancy_trap_small_cofactor h_qpn hP hP_ge).2
  dsimp only [S] at hfinal
  omega

private lemma sl_coprime_of_not_mem {N P q : ℕ} {rest chosen : List ℕ}
    (h_qpn : IsQuasiperfect N) (hq : q.Prime) (hq_neP : q ≠ P)
    (hcov : ∀ p ∈ N.primeFactors.erase P, p ∈ chosen ∨ p ∈ rest)
    (hnc : q ∉ chosen) (hnr : q ∉ rest) :
    Nat.Coprime N q := by
  have hndvd : ¬ (q ∣ N) := fun hd => by
    have hq_pf : q ∈ N.primeFactors.erase P :=
      Finset.mem_erase.mpr ⟨hq_neP, Nat.mem_primeFactors.mpr ⟨hq, hd, h_qpn.1.ne'⟩⟩
    rcases hcov q hq_pf with hc | hr
    · exact hnc hc
    · exact hnr hr
  exact ((hq.coprime_iff_not_dvd).mpr hndvd).symm

private lemma sl_dfs_pruning_contra {N P : ℕ}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hP_ge : 97 ≤ P)
    (hv : ValidSLState N P rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen) :
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let ceilP := cond has3 (isEulerCeilingExceeded true eNum eDen)
                   (cond no3 (isEulerCeilingExceeded false eNum eDen) false)
    let floorP := Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen))
    let maxCount := Nat.add (Nat.add count remLen) 1
    let omegaP := cond has3 (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
                    (cond no3
                      (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                        (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                      false)
    let ovfP := isSmallCofactorOverflow lNum lDen
    (ceilP = true ∨ floorP = true ∨ omegaP = true ∨ ovfP = true) → False := by
  intro no3 no5 ceilP floorP maxCount omegaP ovfP hpruned
  have hchosen_pf_full : ∀ p ∈ chosen, p ∈ N.primeFactors := fun p hp =>
    Finset.mem_of_mem_erase (hv.chosen_pf p hp)
  have h3_dvd : has3 = true → 3 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hchosen_pf_full 3 (hv.has3_iff.mp h))
  have hno3_cop : no3 = true → N.gcd 3 = 1 := fun h => by
    change (!has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p) = true at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have h3_not_c : 3 ∉ chosen := fun hc => by
      have := hv.has3_iff.mpr hc; rw [h.1] at this; cases this
    have h3_not_r : 3 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps =>
        have hlt : 3 < p := Nat.blt_eq.mp h.2
        exact not_mem_of_lt_head hv.rest_pw hlt
    exact (sl_coprime_of_not_mem h_qpn Nat.prime_three (by omega) hv.cov h3_not_c h3_not_r).gcd_eq_one
  rcases hpruned with hceil | hfloor | homega | hovf
  · change cond has3 (isEulerCeilingExceeded true eNum eDen)
      (cond no3 (isEulerCeilingExceeded false eNum eDen) false) = true at hceil
    cases h3b : has3 with
    | true =>
      rw [h3b, cond_true, hv.eNum_eq, hv.eDen_eq] at hceil
      exact euler_ceil_contra (has3 := true) h_qpn hv.chosen_nd hchosen_pf_full
        (fun _ => h3_dvd h3b) (fun h => by cases h) hceil
    | false =>
      rw [h3b, cond_false] at hceil
      cases hn3 : no3 with
      | false => rw [hn3, cond_false] at hceil; cases hceil
      | true =>
        rw [hn3, cond_true, hv.eNum_eq, hv.eDen_eq] at hceil
        exact euler_ceil_contra (has3 := false) h_qpn hv.chosen_nd hchosen_pf_full
          (fun h => by cases h) (fun _ => hno3_cop hn3) hceil
  · change Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum))
      (Nat.mul 192 (Nat.mul uDen sufDen)) = true at hfloor
    simp only [Nat.ble_eq, nat_mul_eq] at hfloor
    rw [hv.sufNum_eq, hv.sufDen_eq] at hfloor
    exact sl_euler_floor_contra h_qpn hP hP_ge hv.rest_nd hv.rest_pr hv.chosen_pf
      hv.cov hv.uDen_pos hv.u_bound hfloor
  · have hcard_le : N.primeFactors.card ≤ chosen.length + rest.length + 1 := by
      have hsub : N.primeFactors.erase P ⊆ (chosen ++ rest).toFinset := fun q hq => by
        rw [List.mem_toFinset, List.mem_append]; exact hv.cov q hq
      have herase_card : (N.primeFactors.erase P).card + 1 = N.primeFactors.card :=
        Finset.card_erase_add_one hP
      have h1 : (N.primeFactors.erase P).card ≤ chosen.length + rest.length :=
        calc (N.primeFactors.erase P).card
            ≤ (chosen ++ rest).toFinset.card := Finset.card_le_card hsub
          _ ≤ (chosen ++ rest).length := List.toFinset_card_le _
          _ = chosen.length + rest.length := List.length_append
      omega
    change cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
      (cond no3
        (cond no5 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
          (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
        false) = true at homega
    cases h3b : has3 with
    | true =>
      rw [h3b, cond_true] at homega
      simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
        UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at homega
      have h7 := qpn_div_3_omega_bound h_qpn (h3_dvd h3b)
      omega
    | false =>
      rw [h3b, cond_false] at homega
      cases hn3 : no3 with
      | false => rw [hn3, cond_false] at homega; cases homega
      | true =>
        rw [hn3, cond_true] at homega
        have hcop3 := hno3_cop hn3
        cases hn5 : no5 with
        | true =>
          rw [hn5, cond_true] at homega
          simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq] at homega
          dsimp only [no5] at hn5
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hn5
          have h5_not_c : 5 ∉ chosen := fun hc => by
            have := hv.has5_iff.mpr hc; rw [hn5.1] at this; cases this
          have h5_not_r : 5 ∉ rest := by
            cases rest with
            | nil => simp
            | cons p ps =>
              have hlt : 5 < p := Nat.blt_eq.mp hn5.2
              exact not_mem_of_lt_head hv.rest_pw hlt
          have h5c : Nat.Coprime N 5 :=
            sl_coprime_of_not_mem h_qpn (by decide) (by omega) hv.cov h5_not_c h5_not_r
          have hcop15 : N.gcd 15 = 1 :=
            (Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr hcop3) h5c).gcd_eq_one
          have h15 := qpn_coprime_15_omega_bound h_qpn hcop15
          omega
        | false =>
          rw [hn5, cond_false] at homega
          simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
            UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at homega
          have h9 := qpn_coprime_3_omega_ge_9 h_qpn hcop3
          omega
  · exact sl_early_overflow_contra h_qpn hP hP_ge hv.chosen_pf hv.lDen_pos hv.l_bound hovf

private lemma validSLState_exclude {N P p : ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidSLState N P (p :: ps) sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_not : p ∉ N.primeFactors.erase P) :
    ValidSLState N P ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1)) (Nat.sub remLen 1)
      chosen has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen := by
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  have hp_pos : 0 < p := hp_pr.pos
  have hpm1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
  refine {
    rest_nd := (List.nodup_cons.mp hv.rest_nd).2
    rest_pw := (List.pairwise_cons.mp hv.rest_pw).2
    chosen_nd := hv.chosen_nd
    chosen_lt_rest := fun c hc r hr => hv.chosen_lt_rest c hc r (List.mem_cons_of_mem p hr)
    disj := fun q hq => hv.disj q (List.mem_cons_of_mem p hq)
    rest_pr := fun q hq => hv.rest_pr q (List.mem_cons_of_mem p hq)
    chosen_pf := hv.chosen_pf
    cov := fun q hq => by
      rcases hv.cov q hq with hc | hr
      · exact Or.inl hc
      · rcases List.mem_cons.mp hr with rfl | hps
        · exact absurd hq hp_not
        · exact Or.inr hps
    has3_iff := hv.has3_iff
    has5_iff := hv.has5_iff
    v3_spec := hv.v3_spec
    v7_spec := hv.v7_spec
    v3f_has3 := hv.v3f_has3
    v7f_has7 := hv.v7f_has7
    count_eq := hv.count_eq
    eNum_eq := hv.eNum_eq
    eDen_eq := hv.eDen_eq
    sufNum_eq := by
      rw [hv.sufNum_eq]
      simp only [NumberTheory.ReflectivePrimitives.prodList, nat_div_eq, nat_mul_eq]
      exact Nat.mul_div_cancel_left _ hp_pos
    sufDen_eq := by
      rw [hv.sufDen_eq]
      simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_div_eq, nat_mul_eq, nat_sub_eq]
      exact Nat.mul_div_cancel_left _ hpm1_pos
    remLen_eq := by
      rw [hv.remLen_eq]
      simp only [List.length_cons, nat_sub_eq, Nat.add_sub_cancel]
    uDen_pos := hv.uDen_pos
    u_bound := hv.u_bound
    lDen_pos := hv.lDen_pos
    l_bound := hv.l_bound
  }

private lemma validSLState_include_gen {N P p uP uQ lP lQ : ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 has3' has5' v3Fixed4' v7Fixed2' : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidSLState N P (p :: ps) sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_in : p ∈ N.primeFactors.erase P)
    (hhas3' : has3' = true ↔ 3 ∈ p :: chosen)
    (hhas5' : has5' = true ↔ 5 ∈ p :: chosen)
    (hv3' : 3 ∈ p :: chosen → (v3Fixed4' = true → N.factorization 3 = 4) ∧
                              (v3Fixed4' = false → 12 ≤ N.factorization 3))
    (hv7' : 7 ∈ p :: chosen → has3' = false → (v7Fixed2' = true → N.factorization 7 = 2) ∧
                                              (v7Fixed2' = false → 4 ≤ N.factorization 7))
    (hv3f' : v3Fixed4' = true → 3 ∈ p :: chosen)
    (hv7f' : v7Fixed2' = true → 7 ∈ p :: chosen ∧ has3' = false)
    (huQ_pos : 0 < uQ)
    (hu_step : sigma (p ^ N.factorization p) * uQ ≤ p ^ N.factorization p * uP)
    (hlQ_pos : 0 < lQ)
    (hl_step : lP * p ^ N.factorization p ≤ lQ * sigma (p ^ N.factorization p)) :
    ValidSLState N P ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1)) (Nat.sub remLen 1)
      (p :: chosen) has3' has5' v3Fixed4' v7Fixed2'
      (Nat.add count 1) (Nat.mul eNum p) (Nat.mul eDen (Nat.sub p 1))
      (Nat.mul uNum uP) (Nat.mul uDen uQ) (Nat.mul lNum lP) (Nat.mul lDen lQ) := by
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  have hp_pos : 0 < p := hp_pr.pos
  have hpm1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
  have hp_not_c : p ∉ chosen := hv.disj p List.mem_cons_self
  have hp_not_fin : p ∉ chosen.toFinset := by simpa [List.mem_toFinset] using hp_not_c
  have hp_not_ps : p ∉ ps := (List.nodup_cons.mp hv.rest_nd).1
  have hP_ins : prodPow N (p :: chosen).toFinset =
      p ^ N.factorization p * prodPow N chosen.toFinset := by
    simp only [List.toFinset_cons, prodPow, Finset.prod_insert hp_not_fin]
  have hS_ins : prodSigma N (p :: chosen).toFinset =
      sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset := by
    simp only [List.toFinset_cons, prodSigma, Finset.prod_insert hp_not_fin]
  refine {
    rest_nd := (List.nodup_cons.mp hv.rest_nd).2
    rest_pw := (List.pairwise_cons.mp hv.rest_pw).2
    chosen_nd := List.nodup_cons.mpr ⟨hp_not_c, hv.chosen_nd⟩
    chosen_lt_rest := fun c hc r hr => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.pairwise_cons.mp hv.rest_pw).1 r hr
      · exact hv.chosen_lt_rest c hc' r (List.mem_cons_of_mem p hr)
    disj := fun q hq hmem => by
      rcases List.mem_cons.mp hmem with rfl | hc
      · exact hp_not_ps hq
      · exact hv.disj q (List.mem_cons_of_mem p hq) hc
    rest_pr := fun q hq => hv.rest_pr q (List.mem_cons_of_mem p hq)
    chosen_pf := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hc
      · exact hp_in
      · exact hv.chosen_pf q hc
    cov := fun q hq => by
      rcases hv.cov q hq with hc | hr
      · exact Or.inl (List.mem_cons_of_mem p hc)
      · rcases List.mem_cons.mp hr with rfl | hps
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hps
    has3_iff := hhas3'
    has5_iff := hhas5'
    v3_spec := hv3'
    v7_spec := hv7'
    v3f_has3 := hv3f'
    v7f_has7 := hv7f'
    count_eq := by simp [hv.count_eq]
    eNum_eq := by simp only [NumberTheory.ReflectivePrimitives.prodList, nat_mul_eq, hv.eNum_eq, mul_comm]
    eDen_eq := by
      simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_mul_eq, nat_sub_eq, hv.eDen_eq, mul_comm]
    sufNum_eq := by
      rw [hv.sufNum_eq]
      simp only [NumberTheory.ReflectivePrimitives.prodList, nat_div_eq, nat_mul_eq]
      exact Nat.mul_div_cancel_left _ hp_pos
    sufDen_eq := by
      rw [hv.sufDen_eq]
      simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_div_eq, nat_mul_eq, nat_sub_eq]
      exact Nat.mul_div_cancel_left _ hpm1_pos
    remLen_eq := by
      rw [hv.remLen_eq]
      simp only [List.length_cons, nat_sub_eq, Nat.add_sub_cancel]
    uDen_pos := by simp only [nat_mul_eq]; exact Nat.mul_pos hv.uDen_pos huQ_pos
    u_bound := by
      rw [hS_ins, hP_ins]
      simp only [nat_mul_eq]
      calc sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset * (uDen * uQ)
          = (sigma (p ^ N.factorization p) * uQ) * (prodSigma N chosen.toFinset * uDen) := by ring
        _ ≤ (p ^ N.factorization p * uP) * (prodPow N chosen.toFinset * uNum) :=
            Nat.mul_le_mul hu_step hv.u_bound
        _ = p ^ N.factorization p * prodPow N chosen.toFinset * (uNum * uP) := by ring
    lDen_pos := by simp only [nat_mul_eq]; exact Nat.mul_pos hv.lDen_pos hlQ_pos
    l_bound := by
      rw [hP_ins, hS_ins]
      simp only [nat_mul_eq]
      calc lNum * lP * (p ^ N.factorization p * prodPow N chosen.toFinset)
          = (lP * p ^ N.factorization p) * (lNum * prodPow N chosen.toFinset) := by ring
        _ ≤ (lQ * sigma (p ^ N.factorization p)) * (lDen * prodSigma N chosen.toFinset) :=
            Nat.mul_le_mul hl_step hv.l_bound
        _ = lDen * lQ * (sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset) := by ring
  }

private lemma sl_dfs_branch_step {N P p : ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidSLState N P (p :: ps) sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (F : List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool → Bool → Bool → Bool →
         ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hstep :
      let pm1 := Nat.sub p 1
      let nextSufNum := Nat.div sufNum p
      let nextSufDen := Nat.div sufDen pm1
      let nextRemLen := Nat.sub remLen 1
      let nextBit := Nat.mul bit 2
      let nextMask := Nat.add mask bit
      let nextCount := Nat.add count 1
      let nextENum := Nat.mul eNum p
      let nextEDen := Nat.mul eDen pm1
      (cond (Nat.beq p 3)
        (F ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 true false
           nextCount nextENum nextEDen
           (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
           (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4) nextMask nextBit &&
         F ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 false false
           nextCount nextENum nextEDen
           (Nat.mul uNum 3) (Nat.mul uDen 2)
           (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12) nextMask nextBit &&
         F ps nextSufNum nextSufDen nextRemLen chosen false has5 false false
           count eNum eDen uNum uDen lNum lDen mask nextBit)
        (cond (Nat.beq p 7 && !has3)
          (F ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 v3Fixed4 true
             nextCount nextENum nextEDen
             (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
             (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit &&
           F ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 v3Fixed4 false
             nextCount nextENum nextEDen
             (Nat.mul uNum 7) (Nat.mul uDen 6)
             (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
           F ps nextSufNum nextSufDen nextRemLen chosen false has5 v3Fixed4 false
             count eNum eDen uNum uDen lNum lDen mask nextBit)
          (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
           let incOk :=
             cond forbidden true
               (let e0 := minExpFor has3 p
                let powP := Nat.pow p e0
                let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                F ps nextSufNum nextSufDen nextRemLen (p :: chosen) has3 (has5 || Nat.beq p 5)
                  v3Fixed4 v7Fixed2 nextCount nextENum nextEDen
                  (Nat.mul uNum p) (Nat.mul uDen pm1)
                  (Nat.mul lNum sigP) (Nat.mul lDen powP) nextMask nextBit)
           incOk &&
           F ps nextSufNum nextSufDen nextRemLen chosen has3 has5 v3Fixed4 v7Fixed2
             count eNum eDen uNum uDen lNum lDen mask nextBit))) = true)
    (hrec : ∀ {sn sd rl ch h3 h5 v3f v7f cnt en ed un ud ln ld m b},
      ValidSLState N P ps sn sd rl ch h3 h5 v3f v7f cnt en ed un ud ln ld →
      F ps sn sd rl ch h3 h5 v3f v7f cnt en ed un ud ln ld m b = true → False) :
    False := by
  dsimp only at hstep
  have hp_not_c : p ∉ chosen := hv.disj p List.mem_cons_self
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  cases hp3 : Nat.beq p 3 with
  | true =>
    have hp_eq : p = 3 := Nat.beq_eq.mp hp3
    subst hp_eq
    rw [hp3, cond_true] at hstep
    simp only [Bool.and_eq_true] at hstep
    have hhas3_f : has3 = false := by
      cases h3b : has3 with
      | false => rfl
      | true => exact absurd (hv.has3_iff.mp h3b) hp_not_c
    have hv3f_f : v3Fixed4 = false := by
      cases h : v3Fixed4 with
      | false => rfl
      | true => exact absurd (hv.v3f_has3 h) hp_not_c
    have hv7f_f : v7Fixed2 = false := by
      cases h : v7Fixed2 with
      | false => rfl
      | true =>
        have hlt := hv.chosen_lt_rest 7 (hv.v7f_has7 h).1 3 List.mem_cons_self
        omega
    by_cases h3_in : 3 ∈ N.primeFactors.erase P
    · have h3_pf : 3 ∈ N.primeFactors := Finset.mem_of_mem_erase h3_in
      have hge4 := val_3_ge_4 h_qpn h3_pf
      have hmod12 := val_3_mod_12 h_qpn h3_pf
      by_cases hv3_eq4 : N.factorization 3 = 4
      · have hsig4 : sigma (3 ^ N.factorization 3) = SIGMA_3_4 := by
          rw [hv3_eq4, sigma_pp_eq_geom Nat.prime_three]; decide
        have hpow4 : 3 ^ N.factorization 3 = POW_3_4 := by rw [hv3_eq4]; decide
        have hv' := validSLState_include_gen (uP := SIGMA_3_4) (uQ := POW_3_4)
          (lP := SIGMA_3_4) (lQ := POW_3_4)
          (has3' := true) (has5' := has5) (v3Fixed4' := true) (v7Fixed2' := false)
          hv h3_in (by simp)
          (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (fun _ => ⟨fun _ => hv3_eq4, fun h => by cases h⟩)
          (fun _ h => by cases h)
          (fun _ => List.mem_cons_self)
          (fun h => by cases h)
          (by decide)
          (by rw [hsig4, hpow4]; exact le_refl _)
          (by decide)
          (by rw [hsig4, hpow4]; exact le_refl _)
        exact hrec hv' hstep.1.1
      · have hv3_ge12 : 12 ≤ N.factorization 3 := by omega
        have hsig12 : SIGMA_3_12 = sigma (3 ^ 12) := by
          rw [sigma_pp_eq_geom Nat.prime_three]; decide
        have hpow12 : POW_3_12 = 3 ^ 12 := by decide
        have hv' := validSLState_include_gen (uP := 3) (uQ := 2)
          (lP := SIGMA_3_12) (lQ := POW_3_12)
          (has3' := true) (has5' := has5) (v3Fixed4' := false) (v7Fixed2' := false)
          hv h3_in (by simp)
          (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (fun _ => ⟨(fun h => by cases h), fun _ => hv3_ge12⟩)
          (fun _ h => by cases h)
          (fun h => by cases h)
          (fun h => by cases h)
          (by decide)
          (le_of_lt (sigma_pp_lt_euler Nat.prime_three))
          (by decide)
          (by rw [hsig12, hpow12]; exact sigma_pp_mono Nat.prime_three hv3_ge12)
        exact hrec hv' hstep.1.2
    · have hv' := validSLState_exclude hv h3_in
      rw [hhas3_f, hv3f_f, hv7f_f] at hv'
      exact hrec hv' hstep.2
  | false =>
    rw [hp3, cond_false] at hstep
    have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hp3; cases hp3
    cases hp7 : (Nat.beq p 7 && !has3) with
    | true =>
      rw [hp7, cond_true] at hstep
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hp7 hstep
      rcases hp7 with ⟨rfl, hhas3_f⟩
      have hv7f_f : v7Fixed2 = false := by
        cases h : v7Fixed2 with
        | false => rfl
        | true => exact absurd (hv.v7f_has7 h).1 hp_not_c
      by_cases h7_in : 7 ∈ N.primeFactors.erase P
      · have h7_pf : 7 ∈ N.primeFactors := Finset.mem_of_mem_erase h7_in
        have hge2 := qpn_factorization_ge_two h_qpn h7_pf
        obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
        by_cases hv7_eq2 : N.factorization 7 = 2
        · have hsig2 : sigma (7 ^ N.factorization 7) = SIGMA_7_2 := by
            rw [hv7_eq2, sigma_pp_eq_geom (by decide)]; decide
          have hpow2 : 7 ^ N.factorization 7 = POW_7_2 := by rw [hv7_eq2]; decide
          have hv' := validSLState_include_gen (uP := SIGMA_7_2) (uQ := POW_7_2)
            (lP := SIGMA_7_2) (lQ := POW_7_2)
            (has3' := false) (has5' := has5) (v3Fixed4' := v3Fixed4) (v7Fixed2' := true)
            hv h7_in
            (by rw [List.mem_cons]; simp [← hv.has3_iff, hhas3_f])
            (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (fun h3m => by
              rcases List.mem_cons.mp h3m with h | h
              · omega
              · exact hv.v3_spec h)
            (fun _ _ => ⟨fun _ => hv7_eq2, fun h => by cases h⟩)
            (fun h => List.mem_cons_of_mem 7 (hv.v3f_has3 h))
            (fun _ => ⟨List.mem_cons_self, rfl⟩)
            (by decide)
            (by rw [hsig2, hpow2]; exact le_refl _)
            (by decide)
            (by rw [hsig2, hpow2]; exact le_refl _)
          exact hrec hv' hstep.1.1
        · have hv7_ge4 : 4 ≤ N.factorization 7 := by omega
          have hsig4 : SIGMA_7_4 = sigma (7 ^ 4) := by
            rw [sigma_pp_eq_geom (by decide)]; decide
          have hpow4 : POW_7_4 = 7 ^ 4 := by decide
          have hv' := validSLState_include_gen (uP := 7) (uQ := 6)
            (lP := SIGMA_7_4) (lQ := POW_7_4)
            (has3' := false) (has5' := has5) (v3Fixed4' := v3Fixed4) (v7Fixed2' := false)
            hv h7_in
            (by rw [List.mem_cons]; simp [← hv.has3_iff, hhas3_f])
            (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (fun h3m => by
              rcases List.mem_cons.mp h3m with h | h
              · omega
              · exact hv.v3_spec h)
            (fun _ _ => ⟨(fun h => by cases h), fun _ => hv7_ge4⟩)
            (fun h => List.mem_cons_of_mem 7 (hv.v3f_has3 h))
            (fun h => by cases h)
            (by decide)
            (le_of_lt (sigma_pp_lt_euler (by decide)))
            (by decide)
            (by rw [hsig4, hpow4]; exact sigma_pp_mono (by decide) hv7_ge4)
          exact hrec hv' hstep.1.2
      · have hv' := validSLState_exclude hv h7_in
        rw [hhas3_f, hv7f_f] at hv'
        exact hrec hv' hstep.2
    | false =>
      rw [hp7, cond_false] at hstep
      simp only [Bool.and_eq_true] at hstep
      by_cases hp_in : p ∈ N.primeFactors.erase P
      · have hp_pf : p ∈ N.primeFactors := Finset.mem_of_mem_erase hp_in
        cases hforb : ((Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)) with
        | true =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hforb
          rcases hforb with ⟨rfl, hv3f⟩ | ⟨rfl, hv7f⟩
          · have h3_in : 3 ∈ chosen := hv.v3f_has3 hv3f
            have h3_dvd : 3 ∣ N :=
              Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hv.chosen_pf 3 h3_in))
            have h11_dvd : 11 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
            have h33_dvd : 33 ∣ N :=
              (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3_dvd h11_dvd
            have hge6 := val_3_ge_6_of_div_33 h_qpn h33_dvd
            have heq4 := (hv.v3_spec h3_in).1 hv3f
            omega
          · obtain ⟨h7_in, hno3⟩ := hv.v7f_has7 hv7f
            have h7_dvd : 7 ∣ N :=
              Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hv.chosen_pf 7 h7_in))
            have h19_dvd : 19 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
            have hge4 := val_7_ge_4_of_div_19 h_qpn h7_dvd h19_dvd
            have heq2 := (hv.v7_spec h7_in hno3).1 hv7f
            omega
        | false =>
          rw [hforb, cond_false] at hstep
          have h3_dvd : has3 = true → 3 ∣ N := fun h =>
            Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hv.chosen_pf 3 (hv.has3_iff.mp h)))
          obtain ⟨he0_le, _⟩ := minExpFor_sound h_qpn hp_pf h3_dvd
          have hp_ne7_when_no3 : has3 = false → p ≠ 7 := fun hno3 heq => by
            subst heq; simp [hno3] at hp7
          have hpm1_pos : 0 < Nat.sub p 1 := by
            simp only [nat_sub_eq]; have := hp_pr.two_le; omega
          have hsig_eq : Nat.div (Nat.sub (Nat.mul (Nat.pow p (minExpFor has3 p)) p) 1) (Nat.sub p 1) =
              sigma (p ^ minExpFor has3 p) := sigmaPPFast_mul_eq_sigma hp_pr
          have hv' := validSLState_include_gen
            (uP := p) (uQ := Nat.sub p 1)
            (lP := Nat.div (Nat.sub (Nat.mul (Nat.pow p (minExpFor has3 p)) p) 1) (Nat.sub p 1))
            (lQ := Nat.pow p (minExpFor has3 p))
            (has3' := has3) (has5' := has5 || Nat.beq p 5)
            (v3Fixed4' := v3Fixed4) (v7Fixed2' := v7Fixed2)
            hv hp_in
            (by rw [List.mem_cons, hv.has3_iff]; exact ⟨Or.inr, fun h => h.elim (fun he => absurd he.symm hp_ne3) id⟩)
            (by
              rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, hv.has5_iff]
              exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
                fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩)
            (fun h3m => hv.v3_spec ((List.mem_cons.mp h3m).resolve_left (fun he => hp_ne3 he.symm)))
            (fun h7m hno3 => hv.v7_spec ((List.mem_cons.mp h7m).resolve_left
              (fun he => hp_ne7_when_no3 hno3 he.symm)) hno3)
            (fun h => List.mem_cons_of_mem p (hv.v3f_has3 h))
            (fun h => ⟨List.mem_cons_of_mem p (hv.v7f_has7 h).1, (hv.v7f_has7 h).2⟩)
            hpm1_pos
            (by simp only [nat_sub_eq]; exact le_of_lt (sigma_pp_lt_euler hp_pr))
            (by simp only [nat_pow_eq]; exact Nat.pow_pos hp_pr.pos)
            (by rw [hsig_eq]; simp only [nat_pow_eq]; exact sigma_pp_mono hp_pr he0_le)
          exact hrec hv' hstep.1
      · exact hrec (validSLState_exclude hv hp_in) hstep.2

private lemma checkSecondLargestDFS_sound
    {N P fuel : ℕ} {certs : BTree SecondLargestSubsetCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hP_ge : 97 ≤ P)
    (hv : ValidSLState N P rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hcheck : checkSecondLargestDFS certs fuel rest sufNum sufDen remLen chosen
                has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction rest generalizing sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | nil =>
    unfold checkSecondLargestDFS at hcheck
    dsimp only at hcheck
    have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
    dsimp only at hcontra
    cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
        (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
    | true => exact hcontra (Or.inl h1)
    | false =>
      rw [h1, cond_false] at hcheck
      cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
      | true => exact hcontra (Or.inr (Or.inl h2))
      | false =>
        rw [h2, cond_false] at hcheck
        cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
            (cond (!has3 && true)
              (cond (!has5 && true)
                (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
              false) with
        | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
        | false =>
          rw [h3, cond_false] at hcheck
          cases h4 : isSmallCofactorOverflow lNum lDen with
          | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
          | false =>
            rw [h4, cond_false] at hcheck
            cases hlu : lookupBTree (leafKey mask v3Fixed4 v7Fixed2) certs with
            | none => rw [hlu] at hcheck; cases hcheck
            | some sc =>
              rw [hlu] at hcheck
              dsimp only at hcheck
              unfold checkSecondLargestSubset at hcheck
              cases hbuild : buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen sc.initExps with
              | none => rw [hbuild] at hcheck; cases hcheck
              | some entries =>
                rw [hbuild] at hcheck
                dsimp only at hcheck
                have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
                  Finset.mem_of_mem_erase (hv.chosen_pf q hq)
                have h3_dvd : has3 = true → 3 ∣ N := fun h =>
                  Nat.dvd_of_mem_primeFactors (hchosen_pf_full 3 (hv.has3_iff.mp h))
                obtain ⟨hv_ent, hmap⟩ := buildInitEntries_sound h_qpn h3_dvd hchosen_pf_full
                  hv.chosen_nd hchosen_pf_full hv.v3_spec hv.v7_spec hbuild
                have hfull : (entries.map (·.p)).toFinset = N.primeFactors.erase P := by
                  rw [hmap]
                  ext q
                  simp only [List.mem_toFinset]
                  exact ⟨hv.chosen_pf q, fun hq => (hv.cov q hq).resolve_right (by simp)⟩
                exact checkSecondLargestTree_sound h_qpn hP hP_ge h3_dvd hv.chosen_pf hv_ent hfull hcheck
  | cons p ps ih =>
    unfold checkSecondLargestDFS at hcheck
    dsimp only at hcheck
    have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
    dsimp only at hcontra
    cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
        (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
    | true => exact hcontra (Or.inl h1)
    | false =>
      rw [h1, cond_false] at hcheck
      cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
      | true => exact hcontra (Or.inr (Or.inl h2))
      | false =>
        rw [h2, cond_false] at hcheck
        cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
            (cond (!has3 && Nat.blt 3 p)
              (cond (!has5 && Nat.blt 5 p)
                (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
              false) with
        | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
        | false =>
          rw [h3, cond_false] at hcheck
          cases h4 : isSmallCofactorOverflow lNum lDen with
          | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
          | false =>
            rw [h4, cond_false] at hcheck
            exact sl_dfs_branch_step h_qpn hv (checkSecondLargestDFS certs fuel) hcheck
              (fun hv' hrec => ih hv' hrec)

private lemma checkSecondLargestSkeletonAux_sound
    {N P fuel depth : ℕ} {specs : List SmoothnessShardSpec}
    {shardCerts : ℕ → BTree SecondLargestSubsetCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hP_ge : 97 ≤ P)
    (hshards : ∀ sp ∈ specs, checkSecondLargestShard fuel sp.state (shardCerts sp.shardId) = true)
    (hv : ValidSLState N P rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hskel : checkSecondLargestSkeletonAux specs depth rest sufNum sufDen remLen chosen
               has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction depth generalizing rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | zero =>
    unfold checkSecondLargestSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              obtain ⟨sp, hsp_mem, hst_eq⟩ := memShardSpec_sound hskel
              have hsh := hshards sp hsp_mem
              unfold checkSecondLargestShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkSecondLargestDFS_sound h_qpn hP hP_ge hv hsh
    | cons p ps =>
      have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              obtain ⟨sp, hsp_mem, hst_eq⟩ := memShardSpec_sound hskel
              have hsh := hshards sp hsp_mem
              unfold checkSecondLargestShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkSecondLargestDFS_sound h_qpn hP hP_ge hv hsh
  | succ d ih =>
    unfold checkSecondLargestSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              cases hskel
    | cons p ps =>
      have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              exact sl_dfs_branch_step h_qpn hv (checkSecondLargestSkeletonAux specs d) hskel
                (fun hv' hrec => ih hv' hrec)

/-! ### Part 4: Main Sharded Soundness Theorem -/

private lemma validSLState_root {N P B : ℕ} {primes : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hpool : checkOddPrimePool B primes = true)
    (h_all_lt : ∀ p ∈ N.primeFactors.erase P, p < B) :
    ValidSLState N P primes (prodList primes) (prodPredList primes) primes.length
      [] false false false false 0 1 1 1 1 1 1 := by
  obtain ⟨hnd, hpw, hpr, hcov_pool⟩ := checkOddPrimePool_sound hpool
  refine {
    rest_nd := hnd
    rest_pw := hpw
    chosen_nd := List.nodup_nil
    chosen_lt_rest := by simp
    disj := by simp
    rest_pr := hpr
    chosen_pf := by simp
    cov := fun p hp =>
      have hp_pf := Finset.mem_of_mem_erase hp
      Or.inr (hcov_pool p (Nat.prime_of_mem_primeFactors hp_pf) (qpn_prime_odd h_qpn hp_pf) (h_all_lt p hp))
    has3_iff := by simp
    has5_iff := by simp
    v3_spec := by simp
    v7_spec := by simp
    v3f_has3 := by simp
    v7f_has7 := by simp
    count_eq := rfl
    eNum_eq := rfl
    eDen_eq := rfl
    sufNum_eq := rfl
    sufDen_eq := rfl
    remLen_eq := rfl
    uDen_pos := Nat.one_pos
    u_bound := by simp [prodSigma, prodPow]
    lDen_pos := Nat.one_pos
    l_bound := by simp [prodSigma, prodPow]
  }

/-- Pure-kernel soundness theorem for prefix-sharded second-largest prime factor verification:
    if `checkOddPrimePool B primes = true`, `checkSecondLargestSkeleton primes splitDepth specs = true`,
    and every shard `sp ∈ specs` passes `checkSecondLargestShard`, then every quasiperfect
    number `N` with a prime factor `P ≥ 97` has another prime factor `p ∈ N.primeFactors.erase P`
    satisfying `B ≤ p`. -/
@[ualbf_core_theorem]
theorem verifySecondLargestBoundSharded_sound (B : ℕ) (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SecondLargestSubsetCert)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkSecondLargestSkeleton primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs, checkSecondLargestShard fuel sp.state (shardCerts sp.shardId) = true) :
    ∀ N P : ℕ, IsQuasiperfect N → P ∈ N.primeFactors → 97 ≤ P →
      ∃ p ∈ N.primeFactors.erase P, B ≤ p := by
  intro N P h_qpn hP hP_ge
  by_contra h_no
  push Not at h_no
  exact checkSecondLargestSkeletonAux_sound h_qpn hP hP_ge hshards
    (validSLState_root h_qpn hpool h_no) hskel

end UALBF.QPN.SecondLargest
