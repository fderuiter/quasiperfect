import Mathlib.Tactic
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.Div15ConfigBCore
import Quasiperfect.Kernel.Div15ConfigBVerifier.Helpers
import Quasiperfect.Kernel.Div15ConfigBVerifier.Sweeps
/-!
# Pure-Kernel Refutation of Config B (`17 ∣ N, v_17 = 2`), Positions 0 and 1

Refutes the two orderings where `q` (`v_q = 4`) is among the two smallest primes above `17`:
- **Pos 0** (`q < p_1 < p_2 < p_3`): `q` in `pos0QCandidates`, `(179, 383)` sharded into 5
  depth-9 binary-tree chunks, and 55 other pairs in `pos0OtherPairs`.
- **Pos 1** (`p_1 < q < p_2 < p_3`): `p_1` in `p2Candidates`, 48 `(p_1, q)` pairs in `pos1Pairs`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.Div15Omega20

/-! ### Pure-Kernel `decide` Certifications for Pos 0 and Pos 1 -/

private theorem pos0_q_all_valid : checkPos0QAll = true := by decide
private theorem pos0_p1_specs_valid : checkPos0P1SpecsAll pos0P1Specs = true := by decide
private theorem pos0_pairs_valid_1 : checkPos0PairsList (pos0OtherPairs.take 28) = true := by decide
private theorem pos0_pairs_valid_2 : checkPos0PairsList (pos0OtherPairs.drop 28) = true := by decide

private theorem ub_179_383_valid : checkP4UpperBound N5_179_383 S5_179_383 53532 = true := by decide
private theorem chunk_179_383_0 : check179_383_Chunk 15 = true := by decide
private theorem chunk_179_383_1 : check179_383_Chunk 527 = true := by decide
private theorem chunk_179_383_2 : check179_383_Chunk 1039 = true := by decide
private theorem chunk_179_383_3 : check179_383_Chunk 1551 = true := by decide
private theorem chunk_179_383_4 : check179_383_Chunk 2063 = true := by decide

theorem pos23_p1_all_valid : checkPos23P1All = true := by decide
private theorem pos1_q_specs_valid : checkPos1QSpecsAll pos1QSpecs = true := by decide
private theorem pos1_pairs_valid_1 : checkPos1PairsList (pos1Pairs.take 24) = true := by decide
private theorem pos1_pairs_valid_2 : checkPos1PairsList (pos1Pairs.drop 24) = true := by decide

/-! ### List-Checker Soundness -/

private lemma checkPos0P1SpecsAll_sound :
    ∀ xs : List (ℕ × ℕ × List ℕ), checkPos0P1SpecsAll xs = true →
      ∀ e ∈ xs, checkPos0P1SpecEntry e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkPos0P1SpecsAll at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkPos0P1SpecsAll_sound tl h e htl
    · simp at h

private lemma checkPos0PairsList_sound :
    ∀ xs : List (ℕ × ℕ × ℕ), checkPos0PairsList xs = true →
      ∀ e ∈ xs, checkPos0PairFull e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkPos0PairsList at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkPos0PairsList_sound tl h e htl
    · simp at h

private lemma checkPos1QSpecsAll_sound :
    ∀ xs : List (ℕ × ℕ × List ℕ), checkPos1QSpecsAll xs = true →
      ∀ e ∈ xs, checkPos1QSpecEntry e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkPos1QSpecsAll at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkPos1QSpecsAll_sound tl h e htl
    · simp at h

private lemma checkPos1PairsList_sound :
    ∀ xs : List (ℕ × ℕ × ℕ), checkPos1PairsList xs = true →
      ∀ e ∈ xs, checkPos1PairFull e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkPos1PairsList at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkPos1PairsList_sound tl h e htl
    · simp at h

/-! ### Pos 0 Refutation: `q < p_1 < p_2 < p_3` -/

theorem config_b_with17_pos0_refuted {q p1 p2 p3 : ℕ}
    (hq_p : q.Prime) (hp1_p : p1.Prime)
    (hq_mod24 : q % 24 = 11 ∨ q % 24 = 23) (hq_mod5 : q % 5 ≠ 1) (hq_ne167 : q ≠ 167)
    (hq_tab : isTableExcludedV4 q = false)
    (hmod1 : p1 % 24 = 17 ∨ p1 % 24 = 23) (hmod2 : p2 % 24 = 17 ∨ p2 % 24 = 23)
    (htab1 : isTableExcluded p1 = false)
    (hq_gt : 6 < q) (hq1 : q < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hmain :
      S3 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p1 * p1 + p1 + 1) *
          (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) =
        2 * (N3 * q ^ 4 * (p1 * p1) * (p2 * p2) * (p3 * p3)) + 1) : False := by
  have hN3_pos : 0 < N3 := by decide
  have hS3_ge2 : 2 ≤ S3 := by decide
  have hq_chk := pos0_q_all_valid
  unfold checkPos0QAll at hq_chk; simp only [Bool.and_eq_true] at hq_chk
  have hq_le : q ≤ 485 :=
    checkEulerUB4_sound (by omega)
      (fun h => euler_ratio_pow4 (by omega) h) (fun h => euler_ratio_sq (by omega) h)
      (fun h => euler_ratio_sq (by omega) h) (fun h => euler_ratio_sq (by omega) h)
      hq1 h12 h23 hmain hq_chk.1
  have hstepQ := checkQRange_sound 21 0 hq_chk.2 (q / 24) (by omega) (by omega)
  have hcandQ := checkQMod24Step_sound hstepQ hq_gt hq_le (by omega)
  unfold checkQCand at hcandQ
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_mod_eq,
    Nat.beq_eq, Nat.ble_eq, pow4_eq, sigma4_eq] at hcandQ
  have hncQ : isComposite q = false := by
    cases hc : isComposite q <;> [rfl; exact absurd hq_p (not_prime_of_isComposite hc)]
  simp only [hncQ, hq_mod5, hq_ne167, hq_tab, Bool.false_eq_true, ↓reduceIte] at hcandQ
  by_cases hovQ : 2 * (N3 * q ^ 4) ≤ S3 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
  · exact overflow_3_contra (Nat.mul_pos hN3_pos (by positivity))
      (by omega) (by omega) (by omega)
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) hovQ hmain
  · simp only [hovQ, ↓reduceIte] at hcandQ
    have hq_mem : q ∈ pos0QCandidates := (memNatList_iff pos0QCandidates).mp hcandQ
    have hspec : ∃ hi allowed, (q, hi, allowed) ∈ pos0P1Specs := by
      have hsub : ∀ x ∈ pos0QCandidates, x ∈ pos0P1Specs.map Prod.fst := by decide
      rcases List.mem_map.mp (hsub q hq_mem) with ⟨⟨a, hi, al⟩, hm, rfl⟩
      exact ⟨hi, al, hm⟩
    obtain ⟨p1_hi, allowed, hspec_mem⟩ := hspec
    have hspec_ok := checkPos0P1SpecsAll_sound pos0P1Specs pos0_p1_specs_valid (q, p1_hi, allowed) hspec_mem
    unfold checkPos0P1SpecEntry at hspec_ok
    simp only [nat_mul_eq, nat_add_eq, nat_div_eq, nat_sub_eq, Bool.and_eq_true, pow4_eq,
      sigma4_eq] at hspec_ok
    set N4 := N3 * q ^ 4; set S4 := S3 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
    have hp1_le : p1 ≤ p1_hi := checkP3UpperBound_sound h12 h23 hmain hspec_ok.1
    have hstep1 := checkP3Range_sound (p1_hi / 24 - q / 24 + 1) (q / 24) hspec_ok.2 (p1 / 24)
      (by omega) (by omega)
    have hcand1 := checkP3Mod24Step_sound hstep1 hq1 hp1_le (by omega)
    unfold checkP3Cand at hcand1
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.ble_eq] at hcand1
    have hnc1 : isComposite p1 = false := by
      cases hc : isComposite p1 <;> [rfl; exact absurd hp1_p (not_prime_of_isComposite hc)]
    simp only [hnc1, htab1, Bool.false_eq_true, ↓reduceIte] at hcand1
    by_cases hov1 : 2 * (N4 * (p1 * p1)) ≤ S4 * (p1 * p1 + p1 + 1)
    · exact overflow_2_contra
        (Nat.mul_pos (Nat.mul_pos hN3_pos (by positivity)) (Nat.mul_pos (by omega) (by omega)))
        (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) hov1 hmain
    · simp only [hov1, ↓reduceIte] at hcand1
      have hp1_mem : p1 ∈ allowed := (memNatList_iff allowed).mp hcand1
      have hN6 : 1 ≤ N4 * (p1 * p1) * (p2 * p2) :=
        Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos hN3_pos (by positivity)) (Nat.mul_pos (by omega) (by omega)))
          (Nat.mul_pos (by omega) (by omega))
      have hS6 : 2 ≤ S4 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) := by
        have hq4 : 1 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by omega
        have h1 : 1 ≤ p1 * p1 + p1 + 1 := by omega
        have h2 : 1 ≤ p2 * p2 + p2 + 1 := by omega
        calc 2 ≤ S3 := hS3_ge2
          _ = S3 * 1 * 1 * 1 := by ring
          _ ≤ S3 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) := by
            gcongr
      by_cases h179 : q = 179 ∧ p1 = 383
      · rcases h179 with ⟨rfl, rfl⟩
        have hN5_eq : N5_179_383 = N4 * (383 * 383) := by decide
        have hS5_eq : S5_179_383 = S4 * (383 * 383 + 383 + 1) := by decide
        have hmain' :
            S5_179_383 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) =
              2 * (N5_179_383 * (p2 * p2) * (p3 * p3)) + 1 := by rw [hN5_eq, hS5_eq]; exact hmain
        have hp2_le : p2 ≤ 53532 := checkP4UpperBound_sound h23 hmain' ub_179_383_valid
        set m := p2 / 24
        have hm_range : 15 ≤ m ∧ m < 2575 := by omega
        have hstep2 : checkP4Mod24Step N5_179_383 S5_179_383 383 53532 m = true := by
          by_cases h0 : m < 527
          · exact checkP4Tree_sound 9 15 chunk_179_383_0 m (by omega) (by omega) (by omega)
          by_cases h1 : m < 1039
          · exact checkP4Tree_sound 9 527 chunk_179_383_1 m (by omega) (by omega) (by omega)
          by_cases h2 : m < 1551
          · exact checkP4Tree_sound 9 1039 chunk_179_383_2 m (by omega) (by omega) (by omega)
          by_cases h3 : m < 2063
          · exact checkP4Tree_sound 9 1551 chunk_179_383_3 m (by omega) (by omega) (by omega)
          exact checkP4Tree_sound 9 2063 chunk_179_383_4 m (by omega) (by omega) (by omega)
        have hval := checkP4Mod24Step_sound hstep2 h12 hp2_le (by omega)
        unfold checkP4Val at hval; simp only [nat_mul_eq, nat_add_eq, hN5_eq, hS5_eq] at hval
        exact checkQuadNoRoot_sound hN6 hS6
          (Nat.le_of_lt (lt_trans (by decide : 2 < 383) (lt_trans h12 h23))) hmain hval
      · have hpair_ex : ∃ p2_hi, (q, p1, p2_hi) ∈ pos0OtherPairs := by
          have hcov : pos0P1Specs.all (fun e => e.2.2.all (fun y =>
              (e.1 == 179 && y == 383) || memTripleList e.1 y pos0OtherPairs)) = true := by decide
          have hc := List.all_eq_true.mp (List.all_eq_true.mp hcov (q, p1_hi, allowed) hspec_mem) p1 hp1_mem
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with h | h
          · exact absurd h h179
          · exact (memTripleList_iff pos0OtherPairs).mp h
        obtain ⟨p2_hi, hpair_mem⟩ := hpair_ex
        have hfull : checkPos0PairFull (q, p1, p2_hi) = true := by
          have hmem' : (q, p1, p2_hi) ∈ pos0OtherPairs.take 28 ++ pos0OtherPairs.drop 28 := by
            rwa [List.take_append_drop]
          rcases List.mem_append.mp hmem' with hm | hm
          · exact checkPos0PairsList_sound _ pos0_pairs_valid_1 _ hm
          · exact checkPos0PairsList_sound _ pos0_pairs_valid_2 _ hm
        unfold checkPos0PairFull at hfull
        simp only [nat_mul_eq, nat_add_eq, nat_div_eq, Bool.and_eq_true, Nat.blt_eq, pow4_eq,
          sigma4_eq] at hfull
        obtain ⟨⟨hspan, hub⟩, htree⟩ := hfull
        have hp2_le : p2 ≤ p2_hi := checkP4UpperBound_sound h23 hmain hub
        have hstep2 := checkP4Tree_sound 8 (p1 / 24) htree (p2 / 24) (by omega) (by omega) (by omega)
        have hval := checkP4Mod24Step_sound hstep2 h12 hp2_le (by omega)
        unfold checkP4Val at hval; simp only [nat_mul_eq, nat_add_eq] at hval
        exact checkQuadNoRoot_sound hN6 hS6 (by omega) hmain hval

/-! ### Pos 1 Refutation: `p_1 < q < p_2 < p_3` -/

theorem config_b_with17_pos1_refuted {p1 q p2 p3 : ℕ}
    (hp1_p : p1.Prime) (hq_p : q.Prime)
    (hmod1 : p1 % 24 = 17 ∨ p1 % 24 = 23) (htab1 : isTableExcluded p1 = false)
    (hq_mod24 : q % 24 = 11 ∨ q % 24 = 23) (hq_mod5 : q % 5 ≠ 1) (hq_ne167 : q ≠ 167)
    (hq_tab : isTableExcludedV4 q = false)
    (hmod2 : p2 % 24 = 17 ∨ p2 % 24 = 23)
    (h17_1 : 17 < p1) (h1q : p1 < q) (hq2 : q < p2) (h23 : p2 < p3)
    (hmain :
      S3 * (p1 * p1 + p1 + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
          (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) =
        2 * (N3 * (p1 * p1) * q ^ 4 * (p2 * p2) * (p3 * p3)) + 1) : False := by
  have hN3_pos : 0 < N3 := by decide
  have hS3_ge2 : 2 ≤ S3 := by decide
  have hp1_chk := pos23_p1_all_valid
  unfold checkPos23P1All at hp1_chk; simp only [Bool.and_eq_true] at hp1_chk
  have hp1_le : p1 ≤ 485 :=
    checkEulerUB4_sound (by omega)
      (fun h => euler_ratio_sq (by omega) h) (fun h => euler_ratio_pow4 (by omega) h)
      (fun h => euler_ratio_sq (by omega) h) (fun h => euler_ratio_sq (by omega) h)
      h1q hq2 h23 hmain hp1_chk.1
  have hstep1 := checkP2Range_sound 21 0 hp1_chk.2 (p1 / 24) (by omega) (by omega)
  have hcand1 := checkP2Mod24Step_sound hstep1 h17_1 hp1_le (by omega)
  unfold checkP2Cand at hcand1
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq] at hcand1
  have hnc1 : isComposite p1 = false := by
    cases hc : isComposite p1 <;> [rfl; exact absurd hp1_p (not_prime_of_isComposite hc)]
  simp only [hnc1, htab1, Bool.false_eq_true, ↓reduceIte] at hcand1
  by_cases hov1 : 2 * (N3 * (p1 * p1)) ≤ S3 * (p1 * p1 + p1 + 1)
  · exact overflow_3_contra (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega)))
      (by omega) (by omega) (by omega)
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) hov1 hmain
  · simp only [hov1, ↓reduceIte] at hcand1
    have hp1_mem : p1 ∈ p2Candidates := (memNatList_iff p2Candidates).mp hcand1
    have hspec : ∃ hi allowed, (p1, hi, allowed) ∈ pos1QSpecs := by
      have hsub : ∀ x ∈ p2Candidates, x ∈ pos1QSpecs.map Prod.fst := by decide
      rcases List.mem_map.mp (hsub p1 hp1_mem) with ⟨⟨a, hi, al⟩, hm, rfl⟩
      exact ⟨hi, al, hm⟩
    obtain ⟨q_hi, allowed, hspec_mem⟩ := hspec
    have hspec_ok := checkPos1QSpecsAll_sound pos1QSpecs pos1_q_specs_valid (p1, q_hi, allowed) hspec_mem
    unfold checkPos1QSpecEntry at hspec_ok
    simp only [nat_mul_eq, nat_add_eq, nat_div_eq, nat_sub_eq, Bool.and_eq_true] at hspec_ok
    set N4 := N3 * (p1 * p1); set S4 := S3 * (p1 * p1 + p1 + 1)
    have hq_hi_ge1 : 1 ≤ q_hi := (by decide : ∀ e ∈ pos1QSpecs, 1 ≤ e.2.1) (p1, q_hi, allowed) hspec_mem
    have hq_le : q ≤ q_hi :=
      checkEulerUB3_sound hq_hi_ge1
        (fun h => euler_ratio_pow4 (by omega) h) (fun h => euler_ratio_sq (by omega) h)
        (fun h => euler_ratio_sq (by omega) h) hq2 h23 hmain hspec_ok.1
    have hstepQ := checkQRange_sound (q_hi / 24 - p1 / 24 + 1) (p1 / 24) hspec_ok.2 (q / 24)
      (by omega) (by omega)
    have hcandQ := checkQMod24Step_sound hstepQ h1q hq_le (by omega)
    unfold checkQCand at hcandQ
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_mod_eq,
      Nat.beq_eq, Nat.ble_eq, pow4_eq, sigma4_eq] at hcandQ
    have hncQ : isComposite q = false := by
      cases hc : isComposite q <;> [rfl; exact absurd hq_p (not_prime_of_isComposite hc)]
    simp only [hncQ, hq_mod5, hq_ne167, hq_tab, Bool.false_eq_true, ↓reduceIte] at hcandQ
    by_cases hovQ : 2 * (N4 * q ^ 4) ≤ S4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
    · exact overflow_2_contra
        (Nat.mul_pos (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega))) (pow_pos (by omega) 4))
        (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) hovQ hmain
    · simp only [hovQ, ↓reduceIte] at hcandQ
      have hq_mem : q ∈ allowed := (memNatList_iff allowed).mp hcandQ
      have hpair_ex : ∃ p2_hi, (p1, q, p2_hi) ∈ pos1Pairs := by
        have hcov : ∀ e ∈ pos1QSpecs, ∀ y ∈ e.2.2, memTripleList e.1 y pos1Pairs = true := by decide
        exact (memTripleList_iff pos1Pairs).mp (hcov (p1, q_hi, allowed) hspec_mem q hq_mem)
      obtain ⟨p2_hi, hpair_mem⟩ := hpair_ex
      have hfull : checkPos1PairFull (p1, q, p2_hi) = true := by
        have hmem' : (p1, q, p2_hi) ∈ pos1Pairs.take 24 ++ pos1Pairs.drop 24 := by
          rwa [List.take_append_drop]
        rcases List.mem_append.mp hmem' with hm | hm
        · exact checkPos1PairsList_sound _ pos1_pairs_valid_1 _ hm
        · exact checkPos1PairsList_sound _ pos1_pairs_valid_2 _ hm
      unfold checkPos1PairFull at hfull
      simp only [nat_mul_eq, nat_add_eq, nat_div_eq, Bool.and_eq_true, Nat.blt_eq, pow4_eq,
        sigma4_eq] at hfull
      obtain ⟨⟨hspan, hub⟩, htree⟩ := hfull
      have hp2_le : p2 ≤ p2_hi := checkP4UpperBound_sound h23 hmain hub
      have hstep2 := checkP4Tree_sound 9 (q / 24) htree (p2 / 24) (by omega) (by omega) (by omega)
      have hval := checkP4Mod24Step_sound hstep2 hq2 hp2_le (by omega)
      unfold checkP4Val at hval; simp only [nat_mul_eq, nat_add_eq] at hval
      have hN6 : 1 ≤ N4 * q ^ 4 * (p2 * p2) :=
        Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega))) (pow_pos (by omega) 4))
          (Nat.mul_pos (by omega) (by omega))
      have hS6 : 2 ≤ S4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p2 * p2 + p2 + 1) := by
        have h1 : 1 ≤ p1 * p1 + p1 + 1 := by omega
        have hq4 : 1 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by omega
        have h2 : 1 ≤ p2 * p2 + p2 + 1 := by omega
        calc 2 ≤ S3 := hS3_ge2
          _ = S3 * 1 * 1 * 1 := by ring
          _ ≤ S3 * (p1 * p1 + p1 + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p2 * p2 + p2 + 1) := by
            gcongr
      exact checkQuadNoRoot_sound hN6 hS6 (by omega) hmain hval

end UALBF.QPN.Div15ConfigB
