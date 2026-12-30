import Mathlib.Tactic.Ring
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.Div15ConfigBCore
/-!
# Soundness of Mod-24 Range and Binary-Tree Sweeps for Config B

Proves soundness of the pure-Init list lookups, linear mod-24 range sweeps, and
binary-tree sweeps used by `Div15ConfigBVerifier` and `Div3Omega22Verifier`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.Div15Omega20

lemma memNatList_iff {x : ℕ} : ∀ xs : List ℕ, memNatList x xs = true ↔ x ∈ xs
  | [] => by simp [memNatList]
  | y :: ys => by
    unfold memNatList
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.beq_eq]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, memNatList_iff ys]

lemma memTripleList_iff {a b : ℕ} :
    ∀ xs : List (ℕ × ℕ × ℕ), memTripleList a b xs = true ↔ ∃ hi, (a, b, hi) ∈ xs
  | [] => by simp [memTripleList]
  | (x, y, hi) :: rest => by
    unfold memTripleList
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq]
    by_cases hxy : x = a ∧ y = b
    · rcases hxy with ⟨rfl, rfl⟩; simp
    · simp only [hxy, ↓reduceIte, memTripleList_iff rest, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨h, hm⟩; exact ⟨h, Or.inr hm⟩
      · rintro ⟨h, ⟨rfl, rfl, rfl⟩ | hm⟩
        · exact absurd ⟨rfl, rfl⟩ hxy
        · exact ⟨h, hm⟩

lemma checkP2Range_sound {allowed : List ℕ} {hi : ℕ} :
    ∀ steps m0, checkP2Range allowed hi steps m0 = true →
      ∀ m, m0 ≤ m → m < m0 + steps → checkP2Mod24Step allowed hi m = true
  | 0, _, _, _, hlo, hhi => by omega
  | steps + 1, m0, h, m, hlo, hhi => by
    unfold checkP2Range at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at h
    split at h
    · rename_i hm0
      by_cases hm : m = m0
      · subst hm; exact hm0
      · exact checkP2Range_sound steps (m0 + 1) h m (by omega) (by omega)
    · simp at h

lemma checkP2Mod24Step_sound {allowed : List ℕ} {hi m p : ℕ}
    (hstep : checkP2Mod24Step allowed hi m = true)
    (hlo : 17 < p) (hhi : p ≤ hi) (hmod : p = 24 * m + 17 ∨ p = 24 * m + 23) :
    checkP2Cand allowed p = true := by
  unfold checkP2Mod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl <;> (split_ifs at hstep <;> omega)

lemma checkP3Range_sound {N4 S4 p2 hi : ℕ} {allowed : List ℕ} :
    ∀ steps m0, checkP3Range N4 S4 p2 hi allowed steps m0 = true →
      ∀ m, m0 ≤ m → m < m0 + steps → checkP3Mod24Step N4 S4 p2 hi allowed m = true
  | 0, _, _, _, hlo, hhi => by omega
  | steps + 1, m0, h, m, hlo, hhi => by
    unfold checkP3Range at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at h
    split at h
    · rename_i hm0
      by_cases hm : m = m0
      · subst hm; exact hm0
      · exact checkP3Range_sound steps (m0 + 1) h m (by omega) (by omega)
    · simp at h

lemma checkP3Mod24Step_sound {N4 S4 p2 hi m p3 : ℕ} {allowed : List ℕ}
    (hstep : checkP3Mod24Step N4 S4 p2 hi allowed m = true)
    (hlo : p2 < p3) (hhi : p3 ≤ hi) (hmod : p3 = 24 * m + 17 ∨ p3 = 24 * m + 23) :
    checkP3Cand N4 S4 allowed p3 = true := by
  unfold checkP3Mod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl <;> (split_ifs at hstep <;> omega)

lemma checkQRange_sound {Np Sp lo hi : ℕ} {allowed : List ℕ} :
    ∀ steps m0, checkQRange Np Sp lo hi allowed steps m0 = true →
      ∀ m, m0 ≤ m → m < m0 + steps → checkQMod24Step Np Sp lo hi allowed m = true
  | 0, _, _, _, hlo, hhi => by omega
  | steps + 1, m0, h, m, hlo, hhi => by
    unfold checkQRange at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at h
    split at h
    · rename_i hm0
      by_cases hm : m = m0
      · subst hm; exact hm0
      · exact checkQRange_sound steps (m0 + 1) h m (by omega) (by omega)
    · simp at h

lemma checkQMod24Step_sound {Np Sp lo hi m q : ℕ} {allowed : List ℕ}
    (hstep : checkQMod24Step Np Sp lo hi allowed m = true)
    (hlo : lo < q) (hhi : q ≤ hi) (hmod : q = 24 * m + 11 ∨ q = 24 * m + 23) :
    checkQCand Np Sp allowed q = true := by
  unfold checkQMod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl <;> (split_ifs at hstep <;> omega)

lemma checkP4Tree_sound {N5 S5 p3 hi : ℕ} :
    ∀ depth m0, checkP4Tree N5 S5 p3 hi depth m0 = true →
      ∀ m, m0 ≤ m → m < m0 + 2 ^ depth → 24 * m + 17 ≤ hi →
        checkP4Mod24Step N5 S5 p3 hi m = true
  | 0, m0, h, m, hlo, hhi, _ => by
    have : m = m0 := by omega
    subst this; exact h
  | depth + 1, m0, h, m, hlo, hhi, hbound => by
    unfold checkP4Tree at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.blt_eq] at h
    have hnot : ¬ (hi < 24 * m0 + 17) := by omega
    simp only [hnot, ↓reduceIte] at h
    split at h
    · rename_i hleft
      by_cases hside : m < m0 + 2 ^ depth
      · exact checkP4Tree_sound depth m0 hleft m hlo hside hbound
      · have hsh : Nat.shiftLeft 1 depth = 2 ^ depth := by
          change 1 <<< depth = 2 ^ depth; rw [Nat.shiftLeft_eq, one_mul]
        rw [hsh] at h
        exact checkP4Tree_sound depth (m0 + 2 ^ depth) h m (by omega)
          (by rw [pow_succ] at hhi; omega) hbound
    · simp at h

lemma checkP4Mod24Step_sound {N5 S5 p3 hi m p4 : ℕ}
    (hstep : checkP4Mod24Step N5 S5 p3 hi m = true)
    (hlo : p3 < p4) (hhi : p4 ≤ hi) (hmod : p4 = 24 * m + 17 ∨ p4 = 24 * m + 23) :
    checkP4Val N5 S5 p4 = true := by
  unfold checkP4Mod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl <;> (split_ifs at hstep <;> omega)

lemma checkPos2QTree_sound {N5 S5 p2 hi : ℕ} :
    ∀ depth m0, checkPos2QTree N5 S5 p2 hi depth m0 = true →
      ∀ m, m0 ≤ m → m < m0 + 2 ^ depth → 24 * m + 11 ≤ hi →
        checkPos2QMod24Step N5 S5 p2 hi m = true
  | 0, m0, h, m, hlo, hhi, _ => by
    have : m = m0 := by omega
    subst this; exact h
  | depth + 1, m0, h, m, hlo, hhi, hbound => by
    unfold checkPos2QTree at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.blt_eq] at h
    have hnot : ¬ (hi < 24 * m0 + 11) := by omega
    simp only [hnot, ↓reduceIte] at h
    split at h
    · rename_i hleft
      by_cases hside : m < m0 + 2 ^ depth
      · exact checkPos2QTree_sound depth m0 hleft m hlo hside hbound
      · have hsh : Nat.shiftLeft 1 depth = 2 ^ depth := by
          change 1 <<< depth = 2 ^ depth; rw [Nat.shiftLeft_eq, one_mul]
        rw [hsh] at h
        exact checkPos2QTree_sound depth (m0 + 2 ^ depth) h m (by omega)
          (by rw [pow_succ] at hhi; omega) hbound
    · simp at h

lemma checkPos2QMod24Step_sound {N5 S5 p2 hi m q : ℕ}
    (hstep : checkPos2QMod24Step N5 S5 p2 hi m = true)
    (hlo : p2 < q) (hhi : q ≤ hi) (hmod : q = 24 * m + 11 ∨ q = 24 * m + 23) :
    checkPos2QVal N5 S5 q = true := by
  unfold checkPos2QMod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl <;> (split_ifs at hstep <;> omega)

lemma checkPos3Tree_sound {N5 S5 p2 hi : ℕ} :
    ∀ depth m0, checkPos3Tree N5 S5 p2 hi depth m0 = true →
      ∀ m, m0 ≤ m → m < m0 + 2 ^ depth → 24 * m + 17 ≤ hi →
        checkPos3Mod24Step N5 S5 p2 hi m = true
  | 0, m0, h, m, hlo, hhi, _ => by
    have : m = m0 := by omega
    subst this; exact h
  | depth + 1, m0, h, m, hlo, hhi, hbound => by
    unfold checkPos3Tree at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.blt_eq] at h
    have hnot : ¬ (hi < 24 * m0 + 17) := by omega
    simp only [hnot, ↓reduceIte] at h
    split at h
    · rename_i hleft
      by_cases hside : m < m0 + 2 ^ depth
      · exact checkPos3Tree_sound depth m0 hleft m hlo hside hbound
      · have hsh : Nat.shiftLeft 1 depth = 2 ^ depth := by
          change 1 <<< depth = 2 ^ depth; rw [Nat.shiftLeft_eq, one_mul]
        rw [hsh] at h
        exact checkPos3Tree_sound depth (m0 + 2 ^ depth) h m (by omega)
          (by rw [pow_succ] at hhi; omega) hbound
    · simp at h

lemma checkPos3Mod24Step_sound {N5 S5 p2 hi m p3 : ℕ}
    (hstep : checkPos3Mod24Step N5 S5 p2 hi m = true)
    (hlo : p2 < p3) (hhi : p3 ≤ hi) (hmod : p3 = 24 * m + 17 ∨ p3 = 24 * m + 23) :
    checkPos3P3Val N5 S5 p3 = true := by
  unfold checkPos3Mod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl <;> (split_ifs at hstep <;> omega)

/-- Generic overflow contradiction: if `2 * N1 ≤ S1` and `M < T`, then `S1 * T ≠ 2 * (N1 * M) + 1`. -/
lemma overflow_mul_contra {N1 S1 M T : ℕ} (hN1 : 0 < N1) (hMT : M < T)
    (hov : 2 * N1 ≤ S1) (heq : S1 * T = 2 * (N1 * M) + 1) : False := by
  have h1 : 2 * N1 * (M + 1) ≤ 2 * N1 * T := Nat.mul_le_mul_left _ hMT
  have h2 : 2 * N1 * T ≤ S1 * T := Nat.mul_le_mul_right _ hov
  have h3 : 2 * N1 * (M + 1) = 2 * (N1 * M) + 2 * N1 := by ring
  omega

/-- Two-factor overflow contradiction for opaque partial products `N1, S1`. -/
lemma overflow_2_contra {N1 S1 m1 t1 m2 t2 : ℕ}
    (hN1 : 0 < N1) (h1 : m1 < t1) (h2 : m2 ≤ t2) (hm2 : 0 < m2)
    (hov : 2 * N1 ≤ S1) (hmain : S1 * t1 * t2 = 2 * (N1 * m1 * m2) + 1) : False := by
  apply overflow_mul_contra hN1 (M := m1 * m2) (T := t1 * t2)
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hm2) (Nat.mul_le_mul_left t1 h2)
  · exact hov
  · rw [← mul_assoc, hmain]; ring

/-- Three-factor overflow contradiction for opaque partial products `N1, S1`. -/
lemma overflow_3_contra {N1 S1 m1 t1 m2 t2 m3 t3 : ℕ}
    (hN1 : 0 < N1) (h1 : m1 < t1) (h2 : m2 ≤ t2) (h3 : m3 ≤ t3)
    (hm2 : 0 < m2) (hm3 : 0 < m3) (hov : 2 * N1 ≤ S1)
    (hmain : S1 * t1 * t2 * t3 = 2 * (N1 * m1 * m2 * m3) + 1) : False := by
  apply overflow_mul_contra hN1 (M := m1 * m2 * m3) (T := t1 * t2 * t3)
  · have h12 : m1 * m2 < t1 * t2 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hm2) (Nat.mul_le_mul_left t1 h2)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 hm3) (Nat.mul_le_mul_left (t1 * t2) h3)
  · exact hov
  · rw [← mul_assoc, ← mul_assoc, hmain]; ring

end UALBF.QPN.Div15ConfigB
