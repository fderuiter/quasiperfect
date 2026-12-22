import Mathlib.Tactic
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.Div15ConfigBCore
import Quasiperfect.Kernel.Div15ConfigBVerifier.Helpers
import Quasiperfect.Kernel.Div15ConfigBVerifier.Sweeps
import Quasiperfect.Kernel.Div15ConfigBVerifier.SubcaseWith17Pos01
/-!
# Pure-Kernel Refutation of Config B (`17 ∣ N, v_17 = 2`), Positions 2 and 3

Refutes the two orderings where `q` (`v_q = 4`) is among the two largest primes:
- **Pos 2** (`p_1 < p_2 < q < p_3`): final prime `p_3^2` refuted via `checkQuadNoRoot`.
- **Pos 3** (`p_1 < p_2 < p_3 < q`): final prime `q^4` refuted via `checkQuarticNoRoot`.
Both share the exact same 47 `(p_1, p_2)` prefix pairs as `Div15Omega20Core`, with
`(167, 449)` sharded into 9 depth-9 binary-tree chunks.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.Div15Omega20

/-! ### Pure-Kernel `decide` Certifications for Pos 2 and Pos 3 -/

private theorem pos23_p2_specs_valid : checkPos23P2SpecsAll p3Specs = true := by decide
private theorem ub_167_449_valid : checkEulerUB2 N5_167_449 S5_167_449 107960 = true := by decide

private theorem pos2_pairs_valid_1 : checkPos2PairsList (otherPairs.take 23) = true := by decide
private theorem pos2_pairs_valid_2 : checkPos2PairsList (otherPairs.drop 23) = true := by decide
private theorem pos2_167_449_0 : checkPos2_167_449_Chunk 18 = true := by decide
private theorem pos2_167_449_1 : checkPos2_167_449_Chunk 530 = true := by decide
private theorem pos2_167_449_2 : checkPos2_167_449_Chunk 1042 = true := by decide
private theorem pos2_167_449_3 : checkPos2_167_449_Chunk 1554 = true := by decide
private theorem pos2_167_449_4 : checkPos2_167_449_Chunk 2066 = true := by decide
private theorem pos2_167_449_5 : checkPos2_167_449_Chunk 2578 = true := by decide
private theorem pos2_167_449_6 : checkPos2_167_449_Chunk 3090 = true := by decide
private theorem pos2_167_449_7 : checkPos2_167_449_Chunk 3602 = true := by decide
private theorem pos2_167_449_8 : checkPos2_167_449_Chunk 4114 = true := by decide

private theorem pos3_pairs_valid_1 : checkPos3PairsList (otherPairs.take 23) = true := by decide
private theorem pos3_pairs_valid_2 : checkPos3PairsList (otherPairs.drop 23) = true := by decide
private theorem pos3_167_449_0 : checkPos3_167_449_Chunk 18 = true := by decide
private theorem pos3_167_449_1 : checkPos3_167_449_Chunk 530 = true := by decide
private theorem pos3_167_449_2 : checkPos3_167_449_Chunk 1042 = true := by decide
private theorem pos3_167_449_3 : checkPos3_167_449_Chunk 1554 = true := by decide
private theorem pos3_167_449_4 : checkPos3_167_449_Chunk 2066 = true := by decide
private theorem pos3_167_449_5 : checkPos3_167_449_Chunk 2578 = true := by decide
private theorem pos3_167_449_6 : checkPos3_167_449_Chunk 3090 = true := by decide
private theorem pos3_167_449_7 : checkPos3_167_449_Chunk 3602 = true := by decide
private theorem pos3_167_449_8 : checkPos3_167_449_Chunk 4114 = true := by decide

/-! ### List-Checker Soundness & Shared `(p_1, p_2)` Prefix Extraction -/

private lemma checkPos23P2SpecsAll_sound :
    ∀ xs : List (ℕ × ℕ × List ℕ), checkPos23P2SpecsAll xs = true →
      ∀ e ∈ xs, checkPos23P2SpecEntry e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkPos23P2SpecsAll at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkPos23P2SpecsAll_sound tl h e htl
    · simp at h

private lemma checkPos2PairsList_sound :
    ∀ xs : List (ℕ × ℕ × ℕ), checkPos2PairsList xs = true →
      ∀ e ∈ xs, checkPos2PairFull e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkPos2PairsList at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkPos2PairsList_sound tl h e htl
    · simp at h

private lemma checkPos3PairsList_sound :
    ∀ xs : List (ℕ × ℕ × ℕ), checkPos3PairsList xs = true →
      ∀ e ∈ xs, checkPos3PairFull e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkPos3PairsList at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkPos3PairsList_sound tl h e htl
    · simp at h

/-- Shared `(p_1, p_2)` prefix reduction for Pos 2 and Pos 3: forces `(p_1, p_2)` to be
    `(167, 449)` or an entry of `otherPairs`. -/
private lemma pos23_prefix_in_pairs {p1 p2 c d nc nd sc sd : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hmod1 : p1 % 24 = 17 ∨ p1 % 24 = 23) (hmod2 : p2 % 24 = 17 ∨ p2 % 24 = 23)
    (htab1 : isTableExcluded p1 = false) (htab2 : isTableExcluded p2 = false)
    (h17_1 : 17 < p1) (h12 : p1 < p2) (h2c : p2 < c) (hcd : c < d)
    (hnc : nc < sc) (hnd : nd ≤ sd) (hnc_pos : 0 < nc) (hnd_pos : 0 < nd)
    (hce : ∀ u, 2 ≤ u → u ≤ c → sc * (u - 1) ≤ u * nc)
    (hde : ∀ u, 2 ≤ u → u ≤ d → sd * (u - 1) ≤ u * nd)
    (hmain :
      S3 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * sc * sd =
        2 * (N3 * (p1 * p1) * (p2 * p2) * nc * nd) + 1) :
    (p1 = 167 ∧ p2 = 449) ∨ ∃ hi, (p1, p2, hi) ∈ otherPairs := by
  have hN3_pos : 0 < N3 := by decide
  have hp1_chk := pos23_p1_all_valid
  unfold checkPos23P1All at hp1_chk; simp only [Bool.and_eq_true] at hp1_chk
  have hp1_le : p1 ≤ 485 :=
    checkEulerUB4_sound (by omega)
      (fun h => euler_ratio_sq (by omega) h) (fun h => euler_ratio_sq (by omega) h)
      (fun h => by simpa using hce 486 (by omega) h)
      (fun h => by simpa using hde 486 (by omega) h)
      h12 h2c hcd hmain hp1_chk.1
  have hstep1 := checkP2Range_sound 21 0 hp1_chk.2 (p1 / 24) (by omega) (by omega)
  have hcand1 := checkP2Mod24Step_sound hstep1 h17_1 hp1_le (by omega)
  unfold checkP2Cand at hcand1
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq] at hcand1
  have hnc1 : isComposite p1 = false := by
    cases hc : isComposite p1 <;> [rfl; exact absurd hp1_p (not_prime_of_isComposite hc)]
  simp only [hnc1, htab1, Bool.false_eq_true, ↓reduceIte] at hcand1
  by_cases hov1 : 2 * (N3 * (p1 * p1)) ≤ S3 * (p1 * p1 + p1 + 1)
  · exact absurd
      (overflow_3_contra (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega)))
        (by omega) (le_of_lt hnc) hnd hnc_pos hnd_pos hov1 hmain)
      id
  · simp only [hov1, ↓reduceIte] at hcand1
    have hp1_mem : p1 ∈ p2Candidates := (memNatList_iff p2Candidates).mp hcand1
    have hspec : ∃ hi allowed, (p1, hi, allowed) ∈ p3Specs := by
      have hsub : ∀ x ∈ p2Candidates, x ∈ p3Specs.map Prod.fst := by decide
      rcases List.mem_map.mp (hsub p1 hp1_mem) with ⟨⟨a, hi, al⟩, hm, rfl⟩
      exact ⟨hi, al, hm⟩
    obtain ⟨p2_hi, allowed, hspec_mem⟩ := hspec
    have hspec_ok := checkPos23P2SpecsAll_sound p3Specs pos23_p2_specs_valid (p1, p2_hi, allowed) hspec_mem
    unfold checkPos23P2SpecEntry at hspec_ok
    simp only [nat_mul_eq, nat_add_eq, nat_div_eq, nat_sub_eq, Bool.and_eq_true] at hspec_ok
    set N4 := N3 * (p1 * p1); set S4 := S3 * (p1 * p1 + p1 + 1)
    have hp2_hi_ge1 : 1 ≤ p2_hi := by
      have hall : ∀ e ∈ p3Specs, 1 ≤ e.2.1 := by decide
      exact hall (p1, p2_hi, allowed) hspec_mem
    have hp2_le : p2 ≤ p2_hi :=
      checkEulerUB3_sound hp2_hi_ge1
        (fun h => euler_ratio_sq (by omega) h)
        (fun h => by simpa using hce (p2_hi + 1) (by omega) h)
        (fun h => by simpa using hde (p2_hi + 1) (by omega) h)
        h2c hcd hmain hspec_ok.1
    have hstep2 := checkP3Range_sound (p2_hi / 24 - p1 / 24 + 1) (p1 / 24) hspec_ok.2 (p2 / 24)
      (by omega) (by omega)
    have hcand2 := checkP3Mod24Step_sound hstep2 h12 hp2_le (by omega)
    unfold checkP3Cand at hcand2
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.ble_eq] at hcand2
    have hnc2 : isComposite p2 = false := by
      cases hc : isComposite p2 <;> [rfl; exact absurd hp2_p (not_prime_of_isComposite hc)]
    simp only [hnc2, htab2, Bool.false_eq_true, ↓reduceIte] at hcand2
    by_cases hov2 : 2 * (N4 * (p2 * p2)) ≤ S4 * (p2 * p2 + p2 + 1)
    · exact absurd
        (overflow_2_contra
          (Nat.mul_pos (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega)))
            (Nat.mul_pos (by omega) (by omega)))
          hnc hnd hnd_pos hov2 hmain)
        id
    · simp only [hov2, ↓reduceIte] at hcand2
      have hp2_mem : p2 ∈ allowed := (memNatList_iff allowed).mp hcand2
      have hcov : p3Specs.all (fun e => e.2.2.all (fun y =>
          (e.1 == 167 && y == 449) || memTripleList e.1 y otherPairs)) = true := by decide
      have hc := List.all_eq_true.mp (List.all_eq_true.mp hcov (p1, p2_hi, allowed) hspec_mem) p2 hp2_mem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with h | h
      · exact Or.inl h
      · exact Or.inr ((memTripleList_iff otherPairs).mp h)

/-! ### Pos 2 Refutation: `p_1 < p_2 < q < p_3` -/

theorem config_b_with17_pos2_refuted {p1 p2 q p3 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hmod1 : p1 % 24 = 17 ∨ p1 % 24 = 23) (hmod2 : p2 % 24 = 17 ∨ p2 % 24 = 23)
    (htab1 : isTableExcluded p1 = false) (htab2 : isTableExcluded p2 = false)
    (hq_mod24 : q % 24 = 11 ∨ q % 24 = 23)
    (h17_1 : 17 < p1) (h12 : p1 < p2) (h2q : p2 < q) (hq3 : q < p3)
    (hmain :
      S3 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) *
          (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p3 * p3 + p3 + 1) =
        2 * (N3 * (p1 * p1) * (p2 * p2) * q ^ 4 * (p3 * p3)) + 1) : False := by
  have hN3_pos : 0 < N3 := by decide
  have hS3_ge2 : 2 ≤ S3 := by decide
  have hpref := pos23_prefix_in_pairs (c := q) (d := p3)
    (nc := q ^ 4) (nd := p3 * p3) (sc := q ^ 4 + q ^ 3 + q ^ 2 + q + 1) (sd := p3 * p3 + p3 + 1)
    hp1_p hp2_p hmod1 hmod2 htab1 htab2 h17_1 h12 h2q hq3
    (by omega) (by omega) (pow_pos (by omega) 4) (Nat.mul_pos (by omega) (by omega))
    (fun u hu hle => euler_ratio_pow4 hu hle) (fun u hu hle => euler_ratio_sq hu hle) hmain
  have hN6 : 1 ≤ N3 * (p1 * p1) * (p2 * p2) * q ^ 4 :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega)))
        (Nat.mul_pos (by omega) (by omega)))
      (pow_pos (by omega) 4)
  have hS6 : 2 ≤ S3 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
    have h1 : 1 ≤ p1 * p1 + p1 + 1 := by omega
    have h2 : 1 ≤ p2 * p2 + p2 + 1 := by omega
    have hq4 : 1 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by omega
    calc 2 ≤ S3 := hS3_ge2
      _ = S3 * 1 * 1 * 1 := by ring
      _ ≤ S3 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by gcongr
  rcases hpref with ⟨rfl, rfl⟩ | ⟨q_hi, hpair_mem⟩
  · have hN5_eq : N5_167_449 = N3 * (167 * 167) * (449 * 449) := by decide
    have hS5_eq : S5_167_449 = S3 * (167 * 167 + 167 + 1) * (449 * 449 + 449 + 1) := by decide
    have hmain' :
        S5_167_449 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p3 * p3 + p3 + 1) =
          2 * (N5_167_449 * q ^ 4 * (p3 * p3)) + 1 := by rw [hN5_eq, hS5_eq]; exact hmain
    have hq_le : q ≤ 107960 :=
      checkEulerUB2_sound (by decide : 1 ≤ 107960)
        (fun h => euler_ratio_pow4 (by decide) h) (fun h => euler_ratio_sq (by decide) h)
        hq3 hmain' ub_167_449_valid
    set m := q / 24
    have hstepQ : checkPos2QMod24Step N5_167_449 S5_167_449 449 107960 m = true := by
      by_cases h0 : m < 530
      · exact checkPos2QTree_sound 9 18 pos2_167_449_0 m (by omega) (by omega) (by omega)
      by_cases h1 : m < 1042
      · exact checkPos2QTree_sound 9 530 pos2_167_449_1 m (by omega) (by omega) (by omega)
      by_cases h2 : m < 1554
      · exact checkPos2QTree_sound 9 1042 pos2_167_449_2 m (by omega) (by omega) (by omega)
      by_cases h3 : m < 2066
      · exact checkPos2QTree_sound 9 1554 pos2_167_449_3 m (by omega) (by omega) (by omega)
      by_cases h4 : m < 2578
      · exact checkPos2QTree_sound 9 2066 pos2_167_449_4 m (by omega) (by omega) (by omega)
      by_cases h5 : m < 3090
      · exact checkPos2QTree_sound 9 2578 pos2_167_449_5 m (by omega) (by omega) (by omega)
      by_cases h6 : m < 3602
      · exact checkPos2QTree_sound 9 3090 pos2_167_449_6 m (by omega) (by omega) (by omega)
      by_cases h7 : m < 4114
      · exact checkPos2QTree_sound 9 3602 pos2_167_449_7 m (by omega) (by omega) (by omega)
      exact checkPos2QTree_sound 9 4114 pos2_167_449_8 m (by omega) (by omega) (by omega)
    have hval := checkPos2QMod24Step_sound hstepQ h2q hq_le (by omega)
    unfold checkPos2QVal at hval
    simp only [nat_mul_eq, pow4_eq, sigma4_eq, hN5_eq, hS5_eq] at hval
    exact checkQuadNoRoot_sound hN6 hS6
      (Nat.le_of_lt (lt_trans (by decide : 2 < 449) (lt_trans h2q hq3))) hmain hval
  · have hfull : checkPos2PairFull (p1, p2, q_hi) = true := by
      have hmem' : (p1, p2, q_hi) ∈ otherPairs.take 23 ++ otherPairs.drop 23 := by
        rwa [List.take_append_drop]
      rcases List.mem_append.mp hmem' with hm | hm
      · exact checkPos2PairsList_sound _ pos2_pairs_valid_1 _ hm
      · exact checkPos2PairsList_sound _ pos2_pairs_valid_2 _ hm
    unfold checkPos2PairFull at hfull
    simp only [nat_mul_eq, nat_add_eq, nat_div_eq, Bool.and_eq_true, Nat.blt_eq] at hfull
    obtain ⟨⟨hspan, hub⟩, htree⟩ := hfull
    have hq_hi_ge1 : 1 ≤ q_hi := by
      have hall : ∀ e ∈ otherPairs, 1 ≤ e.2.2 := by decide
      exact hall (p1, p2, q_hi) hpair_mem
    have hq_le : q ≤ q_hi :=
      checkEulerUB2_sound hq_hi_ge1
        (fun h => euler_ratio_pow4 (by omega) h) (fun h => euler_ratio_sq (by omega) h)
        hq3 hmain hub
    have hstepQ := checkPos2QTree_sound 10 (p2 / 24) htree (q / 24) (by omega) (by omega) (by omega)
    have hval := checkPos2QMod24Step_sound hstepQ h2q hq_le (by omega)
    unfold checkPos2QVal at hval; simp only [nat_mul_eq, pow4_eq, sigma4_eq] at hval
    exact checkQuadNoRoot_sound hN6 hS6 (by omega) hmain hval

/-! ### Pos 3 Refutation: `p_1 < p_2 < p_3 < q` -/

theorem config_b_with17_pos3_refuted {p1 p2 p3 q : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hmod1 : p1 % 24 = 17 ∨ p1 % 24 = 23) (hmod2 : p2 % 24 = 17 ∨ p2 % 24 = 23)
    (hmod3 : p3 % 24 = 17 ∨ p3 % 24 = 23)
    (htab1 : isTableExcluded p1 = false) (htab2 : isTableExcluded p2 = false)
    (h17_1 : 17 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h3q : p3 < q)
    (hmain :
      S3 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) *
          (p3 * p3 + p3 + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
        2 * (N3 * (p1 * p1) * (p2 * p2) * (p3 * p3) * q ^ 4) + 1) : False := by
  have hN3_pos : 0 < N3 := by decide
  have hS3_ge2 : 2 ≤ S3 := by decide
  have hpref := pos23_prefix_in_pairs (c := p3) (d := q)
    (nc := p3 * p3) (nd := q ^ 4) (sc := p3 * p3 + p3 + 1) (sd := q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
    hp1_p hp2_p hmod1 hmod2 htab1 htab2 h17_1 h12 h23 h3q
    (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) 4)
    (fun u hu hle => euler_ratio_sq hu hle) (fun u hu hle => euler_ratio_pow4 hu hle) hmain
  have hN6 : 1 ≤ N3 * (p1 * p1) * (p2 * p2) * (p3 * p3) :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega)))
        (Nat.mul_pos (by omega) (by omega)))
      (Nat.mul_pos (by omega) (by omega))
  have hS6 : 2 ≤ S3 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) := by
    have h1 : 1 ≤ p1 * p1 + p1 + 1 := by omega
    have h2 : 1 ≤ p2 * p2 + p2 + 1 := by omega
    have h3 : 1 ≤ p3 * p3 + p3 + 1 := by omega
    calc 2 ≤ S3 := hS3_ge2
      _ = S3 * 1 * 1 * 1 := by ring
      _ ≤ S3 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) := by gcongr
  rcases hpref with ⟨rfl, rfl⟩ | ⟨p3_hi, hpair_mem⟩
  · have hN5_eq : N5_167_449 = N3 * (167 * 167) * (449 * 449) := by decide
    have hS5_eq : S5_167_449 = S3 * (167 * 167 + 167 + 1) * (449 * 449 + 449 + 1) := by decide
    have hmain' :
        S5_167_449 * (p3 * p3 + p3 + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
          2 * (N5_167_449 * (p3 * p3) * q ^ 4) + 1 := by rw [hN5_eq, hS5_eq]; exact hmain
    have hp3_le : p3 ≤ 107960 :=
      checkEulerUB2_sound (by decide : 1 ≤ 107960)
        (fun h => euler_ratio_sq (by decide) h) (fun h => euler_ratio_pow4 (by decide) h)
        h3q hmain' ub_167_449_valid
    set m := p3 / 24
    have hstep3 : checkPos3Mod24Step N5_167_449 S5_167_449 449 107960 m = true := by
      by_cases h0 : m < 530
      · exact checkPos3Tree_sound 9 18 pos3_167_449_0 m (by omega) (by omega) (by omega)
      by_cases h1 : m < 1042
      · exact checkPos3Tree_sound 9 530 pos3_167_449_1 m (by omega) (by omega) (by omega)
      by_cases h2 : m < 1554
      · exact checkPos3Tree_sound 9 1042 pos3_167_449_2 m (by omega) (by omega) (by omega)
      by_cases h3 : m < 2066
      · exact checkPos3Tree_sound 9 1554 pos3_167_449_3 m (by omega) (by omega) (by omega)
      by_cases h4 : m < 2578
      · exact checkPos3Tree_sound 9 2066 pos3_167_449_4 m (by omega) (by omega) (by omega)
      by_cases h5 : m < 3090
      · exact checkPos3Tree_sound 9 2578 pos3_167_449_5 m (by omega) (by omega) (by omega)
      by_cases h6 : m < 3602
      · exact checkPos3Tree_sound 9 3090 pos3_167_449_6 m (by omega) (by omega) (by omega)
      by_cases h7 : m < 4114
      · exact checkPos3Tree_sound 9 3602 pos3_167_449_7 m (by omega) (by omega) (by omega)
      exact checkPos3Tree_sound 9 4114 pos3_167_449_8 m (by omega) (by omega) (by omega)
    have hval := checkPos3Mod24Step_sound hstep3 h23 hp3_le (by omega)
    unfold checkPos3P3Val at hval
    simp only [nat_mul_eq, nat_add_eq, hN5_eq, hS5_eq] at hval
    exact checkQuarticNoRoot_sound hN6 hS6
      (Nat.le_of_lt (lt_trans (by decide : 2 < 449) (lt_trans h23 h3q))) hmain hval
  · have hfull : checkPos3PairFull (p1, p2, p3_hi) = true := by
      have hmem' : (p1, p2, p3_hi) ∈ otherPairs.take 23 ++ otherPairs.drop 23 := by
        rwa [List.take_append_drop]
      rcases List.mem_append.mp hmem' with hm | hm
      · exact checkPos3PairsList_sound _ pos3_pairs_valid_1 _ hm
      · exact checkPos3PairsList_sound _ pos3_pairs_valid_2 _ hm
    unfold checkPos3PairFull at hfull
    simp only [nat_mul_eq, nat_add_eq, nat_div_eq, Bool.and_eq_true, Nat.blt_eq] at hfull
    obtain ⟨⟨hspan, hub⟩, htree⟩ := hfull
    have hp3_hi_ge1 : 1 ≤ p3_hi := by
      have hall : ∀ e ∈ otherPairs, 1 ≤ e.2.2 := by decide
      exact hall (p1, p2, p3_hi) hpair_mem
    have hp3_le : p3 ≤ p3_hi :=
      checkEulerUB2_sound hp3_hi_ge1
        (fun h => euler_ratio_sq (by omega) h) (fun h => euler_ratio_pow4 (by omega) h)
        h3q hmain hub
    have hstep3 := checkPos3Tree_sound 10 (p2 / 24) htree (p3 / 24) (by omega) (by omega) (by omega)
    have hval := checkPos3Mod24Step_sound hstep3 h23 hp3_le (by omega)
    unfold checkPos3P3Val at hval; simp only [nat_mul_eq, nat_add_eq] at hval
    exact checkQuarticNoRoot_sound hN6 hS6 (by omega) hmain hval

end UALBF.QPN.Div15ConfigB
