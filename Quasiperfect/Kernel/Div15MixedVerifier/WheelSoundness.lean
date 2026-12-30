import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.Div15MixedCore
import Quasiperfect.Kernel.Div15MixedVerifier.Helpers
/-!
# Soundness of Mod-1680 Wheel and Single-Use Mod-48 Quadratic Sweep

Proves soundness of `checkP5Fast`, `targetsForS6`, `checkWheel1680`, and `checkTree1680`
using the `σ(N) = 2N + 1 ≡ 3 (mod 16)` congruence for odd-square quasiperfect numbers.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Mixed

open Nat
open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties

/-! ### Part 1: Mod-16 / Mod-48 Congruence & `checkP5Fast` Soundness -/

/-- For any odd square `N = m^2`, `2 * N + 1 ≡ 3 (mod 16)`. -/
lemma two_mul_odd_sq_add_one_mod_16 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (2 * N + 1) % 16 = 3 := by
  obtain ⟨⟨k, hk⟩, m, hm⟩ := qpn_is_odd_square h_qpn
  have hmodd : m % 2 = 1 := by
    by_contra h
    have : m % 2 = 0 := by omega
    have : (m ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, this]
    rw [← hm] at this; omega
  have hsq8 : (m ^ 2) % 8 = 1 := by
    have hcases : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
    rcases hcases with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
  rw [hm]; omega

/-- Given `S6 % 16 ∈ {1, 3, 9, 11}`, `p5 % 24 ∈ {17, 23}`, `p6 % 24 ∈ {17, 23}`, and
    `(S6 * (p5^2 + p5 + 1) * (p6^2 + p6 + 1)) % 16 = 3`, the unique residue `(p6 - 1) % 48`
    matches the component of `targetsForS6 S6` selected by `p5 % 16`. -/
lemma targetsForS6_sound {S6 p5 p6 : ℕ}
    (hS6 : S6 % 16 = 1 ∨ S6 % 16 = 3 ∨ S6 % 16 = 9 ∨ S6 % 16 = 11)
    (hp5 : p5 % 24 = 17 ∨ p5 % 24 = 23)
    (hp6 : p6 % 24 = 17 ∨ p6 % 24 = 23)
    (h16 : (S6 * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) % 16 = 3) :
    let (t1, t7, t9, t15) := targetsForS6 S6
    (p5 % 16 = 1 → (p6 - 1) % 48 = t1) ∧
    (p5 % 16 = 7 → (p6 - 1) % 48 = t7) ∧
    (p5 % 16 = 9 → (p6 - 1) % 48 = t9) ∧
    (p5 % 16 = 15 → (p6 - 1) % 48 = t15) := by
  have hp6_16 : p6 % 48 % 16 = p6 % 16 := by omega
  have h16' : ((S6 % 16) * (((p5 % 16) * (p5 % 16) + (p5 % 16) + 1) % 16) *
      ((((p6 % 48) % 16) * ((p6 % 48) % 16) + ((p6 % 48) % 16) + 1) % 16)) % 16 = 3 := by
    rw [hp6_16]
    have hmul :
        (S6 * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) % 16 =
          ((S6 % 16) * (((p5 % 16) * (p5 % 16) + (p5 % 16) + 1) % 16) *
            (((p6 % 16) * (p6 % 16) + (p6 % 16) + 1) % 16)) % 16 := by
      simp [Nat.mul_mod, Nat.add_mod]
    rw [← hmul]; exact h16
  have hp6_mod48 : p6 % 48 = 17 ∨ p6 % 48 = 23 ∨ p6 % 48 = 41 ∨ p6 % 48 = 47 := by omega
  have hdec : ∀ s : Fin 16, s.val = 1 ∨ s.val = 3 ∨ s.val = 9 ∨ s.val = 11 →
      ∀ a : Fin 16, a.val = 1 ∨ a.val = 7 ∨ a.val = 9 ∨ a.val = 15 →
      ∀ b : Fin 48, b.val = 17 ∨ b.val = 23 ∨ b.val = 41 ∨ b.val = 47 →
      (s.val * ((a.val * a.val + a.val + 1) % 16) *
        (((b.val % 16) * (b.val % 16) + (b.val % 16) + 1) % 16)) % 16 = 3 →
      let (t1, t7, t9, t15) := targetsForS6 s.val
      (a.val = 1 → (b.val - 1) % 48 = t1) ∧
      (a.val = 7 → (b.val - 1) % 48 = t7) ∧
      (a.val = 9 → (b.val - 1) % 48 = t9) ∧
      (a.val = 15 → (b.val - 1) % 48 = t15) := by decide
  have ha_cases : p5 % 16 = 1 ∨ p5 % 16 = 7 ∨ p5 % 16 = 9 ∨ p5 % 16 = 15 := by omega
  have hres := hdec ⟨S6 % 16, Nat.mod_lt _ (by decide)⟩ hS6
    ⟨p5 % 16, Nat.mod_lt _ (by decide)⟩ ha_cases
    ⟨p6 % 48, Nat.mod_lt _ (by decide)⟩ hp6_mod48 h16'
  have htar : targetsForS6 (S6 % 16) = targetsForS6 S6 := by
    unfold targetsForS6; simp only [nat_mod_eq, Nat.mod_mod]
  rw [htar] at hres
  have hp6_sub : (p6 - 1) % 48 = (p6 % 48 - 1) % 48 := by omega
  simpa only [hp6_sub] using hres

lemma checkP5Fast_sound {N6 S6 A6 t p5 p6 : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6) (hA6_eq : A6 + S6 = 2 * N6) (hp5 : 2 ≤ p5)
    (heq : S6 * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) =
      2 * (N6 * (p5 * p5) * (p6 * p6)) + 1)
    (ht : (p6 - 1) % 48 = t)
    (hchk : checkP5Fast A6 S6 t p5 = true) : False := by
  set p2 := p5 * p5
  set N7 := N6 * p2
  set S7 := S6 * (p2 + p5 + 1)
  have hN7_pos : 1 ≤ N7 := Nat.mul_pos hN6 (Nat.mul_pos (by omega) (by omega))
  have h2N7_gt : S7 < 2 * N7 := by
    by_contra hle
    have h1 := Nat.mul_le_mul_right (p6 * p6 + p6 + 1) (not_lt.mp hle)
    have h2 : 2 * (N7 * (p6 * p6)) + 2 * N7 ≤ 2 * N7 * (p6 * p6 + p6 + 1) := by
      have : 2 * (N7 * (p6 * p6)) + 2 * N7 = 2 * N7 * (p6 * p6 + 1) := by ring
      rw [this]; apply Nat.mul_le_mul_left; omega
    omega
  have hA7_eq : A6 * p2 - S6 * (p5 + 1) = 2 * N7 - S7 := by
    have h1 : A6 * p2 + S6 * p2 = 2 * N7 := by
      calc A6 * p2 + S6 * p2 = (A6 + S6) * p2 := by ring
        _ = 2 * N6 * p2 := by rw [hA6_eq]
        _ = 2 * N7 := by ring
    have h2 : S7 = S6 * p2 + S6 * (p5 + 1) := by ring
    omega
  set A7 := A6 * p2 - S6 * (p5 + 1)
  have hA7_pos : 1 ≤ A7 := by omega
  have hS7_ge2 : 2 ≤ S7 := by
    calc 2 ≤ S6 := hS6
      _ = S6 * 1 := by ring
      _ ≤ S6 * (p2 + p5 + 1) := Nat.mul_le_mul_left S6 (by omega)
  have hquad : A7 * (p6 * p6) = S7 * (p6 + 1) - 1 := by
    have h1 : A7 + S7 = 2 * N7 := by rw [hA7_eq]; omega
    have h2 : A7 * (p6 * p6) + 1 = S7 * (p6 + 1) := by
      have h3 : (A7 + S7) * (p6 * p6) + 1 = S7 * (p6 * p6 + p6 + 1) := by rw [h1]; linarith
      have h4 : (A7 + S7) * (p6 * p6) = A7 * (p6 * p6) + S7 * (p6 * p6) := by ring
      have h5 : S7 * (p6 * p6 + p6 + 1) = S7 * (p6 * p6) + S7 * (p6 + 1) := by ring
      omega
    have : 1 ≤ S7 * (p6 + 1) := by nlinarith
    omega
  obtain ⟨hp6_eq, hrem⟩ := quad_unique_root hA7_pos hS7_ge2 hquad
  have hk_mod : (S7 / A7) % 48 = t := by
    have : p6 - 1 = S7 / A7 := by rw [hp6_eq]; simp
    rwa [← this]
  unfold checkP5Fast at hchk
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    nat_sub_eq, nat_div_eq, nat_mod_eq, Nat.beq_eq] at hchk
  change (if (S7 / A7) % 48 = t then checkP5Slow A6 S6 p5 else true) = true at hchk
  rw [if_pos hk_mod] at hchk
  unfold checkP5Slow at hchk
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    nat_sub_eq, nat_div_eq, nat_mod_eq, Nat.beq_eq] at hchk
  change (if S7 % A7 * (S7 / A7 + 2) = A7 + 1 then false else true) = true at hchk
  rw [if_pos hrem] at hchk
  exact Bool.false_ne_true hchk

/-! ### Part 2: Mod-1680 Wheel and Binary-Tree Sweep Soundness -/

private lemma cond_true_split {a b : Bool} (h : cond a b false = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢

private lemma wheel1680_extract {A6 S6 t1 t7 t9 t15 b r : ℕ}
    (hw : checkWheel1680 A6 S6 t1 t7 t9 t15 b = true)
    (hr_lt : r < 1680)
    (h24 : r % 24 = 17 ∨ r % 24 = 23) (h5 : r % 5 ≠ 0)
    (h7 : r % 7 ≠ 0 ∧ r % 7 ≠ 2 ∧ r % 7 ≠ 4) :
    checkP5Fast A6 S6
      (if r % 16 = 1 then t1 else if r % 16 = 7 then t7 else if r % 16 = 9 then t9 else t15)
      (b + r) = true := by
  unfold checkWheel1680 at hw
  obtain ⟨h0, hw⟩ := cond_true_split hw
  obtain ⟨h1, hw⟩ := cond_true_split hw
  obtain ⟨h2, hw⟩ := cond_true_split hw
  obtain ⟨h3, hw⟩ := cond_true_split hw
  obtain ⟨h4, hw⟩ := cond_true_split hw
  obtain ⟨h5', hw⟩ := cond_true_split hw
  obtain ⟨h6, h7'⟩ := cond_true_split hw
  by_cases c0 : r < 209
  · unfold checkWheel1680_0 at h0
    obtain ⟨a0, h0⟩ := cond_true_split h0; obtain ⟨a1, h0⟩ := cond_true_split h0
    obtain ⟨a2, h0⟩ := cond_true_split h0; obtain ⟨a3, h0⟩ := cond_true_split h0
    obtain ⟨a4, h0⟩ := cond_true_split h0; obtain ⟨a5, h0⟩ := cond_true_split h0
    obtain ⟨a6, a7⟩ := cond_true_split h0
    have hcases : r = 17 ∨ r = 41 ∨ r = 47 ∨ r = 71 ∨ r = 89 ∨ r = 113 ∨ r = 143 ∨ r = 167 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
  by_cases c1 : r < 407
  · unfold checkWheel1680_1 at h1
    obtain ⟨a0, h1⟩ := cond_true_split h1; obtain ⟨a1, h1⟩ := cond_true_split h1
    obtain ⟨a2, h1⟩ := cond_true_split h1; obtain ⟨a3, h1⟩ := cond_true_split h1
    obtain ⟨a4, h1⟩ := cond_true_split h1; obtain ⟨a5, h1⟩ := cond_true_split h1
    obtain ⟨a6, a7⟩ := cond_true_split h1
    have hcases : r = 209 ∨ r = 239 ∨ r = 257 ∨ r = 281 ∨ r = 311 ∨ r = 353 ∨ r = 377 ∨ r = 383 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
  by_cases c2 : r < 647
  · unfold checkWheel1680_2 at h2
    obtain ⟨a0, h2⟩ := cond_true_split h2; obtain ⟨a1, h2⟩ := cond_true_split h2
    obtain ⟨a2, h2⟩ := cond_true_split h2; obtain ⟨a3, h2⟩ := cond_true_split h2
    obtain ⟨a4, h2⟩ := cond_true_split h2; obtain ⟨a5, h2⟩ := cond_true_split h2
    obtain ⟨a6, a7⟩ := cond_true_split h2
    have hcases : r = 407 ∨ r = 449 ∨ r = 479 ∨ r = 503 ∨ r = 521 ∨ r = 551 ∨ r = 593 ∨ r = 617 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
  by_cases c3 : r < 857
  · unfold checkWheel1680_3 at h3
    obtain ⟨a0, h3⟩ := cond_true_split h3; obtain ⟨a1, h3⟩ := cond_true_split h3
    obtain ⟨a2, h3⟩ := cond_true_split h3; obtain ⟨a3, h3⟩ := cond_true_split h3
    obtain ⟨a4, h3⟩ := cond_true_split h3; obtain ⟨a5, h3⟩ := cond_true_split h3
    obtain ⟨a6, a7⟩ := cond_true_split h3
    have hcases : r = 647 ∨ r = 671 ∨ r = 689 ∨ r = 713 ∨ r = 719 ∨ r = 743 ∨ r = 761 ∨ r = 839 := by
      have hm : r / 24 = 26 ∨ r / 24 = 27 ∨ r / 24 = 28 ∨ r / 24 = 29 ∨
          r / 24 = 30 ∨ r / 24 = 31 ∨ r / 24 = 32 ∨ r / 24 = 33 ∨ r / 24 = 34 ∨ r / 24 = 35 := by omega
      rcases hm with h | h | h | h | h | h | h | h | h | h <;> omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
  by_cases c4 : r < 1049
  · unfold checkWheel1680_4 at h4
    obtain ⟨a0, h4⟩ := cond_true_split h4; obtain ⟨a1, h4⟩ := cond_true_split h4
    obtain ⟨a2, h4⟩ := cond_true_split h4; obtain ⟨a3, h4⟩ := cond_true_split h4
    obtain ⟨a4, h4⟩ := cond_true_split h4; obtain ⟨a5, h4⟩ := cond_true_split h4
    obtain ⟨a6, a7⟩ := cond_true_split h4
    have hcases : r = 857 ∨ r = 881 ∨ r = 887 ∨ r = 911 ∨ r = 929 ∨ r = 953 ∨ r = 983 ∨ r = 1007 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
  by_cases c5 : r < 1247
  · unfold checkWheel1680_5 at h5'
    obtain ⟨a0, h5'⟩ := cond_true_split h5'; obtain ⟨a1, h5'⟩ := cond_true_split h5'
    obtain ⟨a2, h5'⟩ := cond_true_split h5'; obtain ⟨a3, h5'⟩ := cond_true_split h5'
    obtain ⟨a4, h5'⟩ := cond_true_split h5'; obtain ⟨a5, h5'⟩ := cond_true_split h5'
    obtain ⟨a6, a7⟩ := cond_true_split h5'
    have hcases : r = 1049 ∨ r = 1079 ∨ r = 1097 ∨ r = 1121 ∨ r = 1151 ∨ r = 1193 ∨ r = 1217 ∨ r = 1223 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
  by_cases c6 : r < 1487
  · unfold checkWheel1680_6 at h6
    obtain ⟨a0, h6⟩ := cond_true_split h6; obtain ⟨a1, h6⟩ := cond_true_split h6
    obtain ⟨a2, h6⟩ := cond_true_split h6; obtain ⟨a3, h6⟩ := cond_true_split h6
    obtain ⟨a4, h6⟩ := cond_true_split h6; obtain ⟨a5, h6⟩ := cond_true_split h6
    obtain ⟨a6, a7⟩ := cond_true_split h6
    have hcases : r = 1247 ∨ r = 1289 ∨ r = 1319 ∨ r = 1343 ∨ r = 1361 ∨ r = 1391 ∨ r = 1433 ∨ r = 1457 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
  · unfold checkWheel1680_7 at h7'
    obtain ⟨a0, h7'⟩ := cond_true_split h7'; obtain ⟨a1, h7'⟩ := cond_true_split h7'
    obtain ⟨a2, h7'⟩ := cond_true_split h7'; obtain ⟨a3, h7'⟩ := cond_true_split h7'
    obtain ⟨a4, h7'⟩ := cond_true_split h7'; obtain ⟨a5, h7'⟩ := cond_true_split h7'
    obtain ⟨a6, a7⟩ := cond_true_split h7'
    have hcases : r = 1487 ∨ r = 1511 ∨ r = 1529 ∨ r = 1553 ∨ r = 1559 ∨ r = 1583 ∨ r = 1601 ∨ r = 1679 := by
      have hm : r / 24 = 61 ∨ r / 24 = 62 ∨ r / 24 = 63 ∨ r / 24 = 64 ∨
          r / 24 = 65 ∨ r / 24 = 66 ∨ r / 24 = 67 ∨ r / 24 = 68 ∨ r / 24 = 69 := by omega
      rcases hm with h | h | h | h | h | h | h | h | h <;> omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7

lemma checkTree1680_sound {A6 S6 t1 t7 t9 t15 hi : ℕ} :
    ∀ depth m0, checkTree1680 A6 S6 t1 t7 t9 t15 hi depth m0 = true →
      ∀ m, m0 ≤ m → m < m0 + 2 ^ depth → 1680 * m + 17 ≤ hi →
        checkWheel1680 A6 S6 t1 t7 t9 t15 (1680 * m) = true
  | 0, m0, h, m, hlo, hhi, _ => by
    have : m = m0 := by omega
    subst this; simpa [nat_mul_eq] using h
  | depth + 1, m0, h, m, hlo, hhi, hbound => by
    unfold checkTree1680 at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.blt_eq] at h
    have hnot : ¬ (hi < 1680 * m0 + 17) := by omega
    simp only [hnot, ↓reduceIte] at h
    split at h
    · rename_i hleft
      by_cases hside : m < m0 + 2 ^ depth
      · exact checkTree1680_sound depth m0 hleft m hlo hside hbound
      · have hsh : Nat.shiftLeft 1 depth = 2 ^ depth := by
          change 1 <<< depth = 2 ^ depth; rw [Nat.shiftLeft_eq, one_mul]
        rw [hsh] at h
        exact checkTree1680_sound depth (m0 + 2 ^ depth) h m (by omega)
          (by rw [pow_succ] at hhi; omega) hbound
    · simp at h

/-- Master soundness of a single mod-1680 wheel block for `(N6, S6, p5, p6)`. -/
lemma checkWheel1680_refutes {N6 S6 A6 p5 p6 : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6) (hA6_eq : A6 + S6 = 2 * N6)
    (hS6_16 : S6 % 16 = 1 ∨ S6 % 16 = 3 ∨ S6 % 16 = 9 ∨ S6 % 16 = 11)
    (hp5_ge : 2 ≤ p5)
    (hp5_24 : p5 % 24 = 17 ∨ p5 % 24 = 23) (hp5_5 : p5 % 5 ≠ 0)
    (hp5_7 : p5 % 7 ≠ 0 ∧ p5 % 7 ≠ 2 ∧ p5 % 7 ≠ 4)
    (hp6_24 : p6 % 24 = 17 ∨ p6 % 24 = 23)
    (h16 : (S6 * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) % 16 = 3)
    (heq : S6 * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) =
      2 * (N6 * (p5 * p5) * (p6 * p6)) + 1)
    (hw : checkWheel1680 A6 S6 (targetsForS6 S6).1 (targetsForS6 S6).2.1
            (targetsForS6 S6).2.2.1 (targetsForS6 S6).2.2.2 (1680 * (p5 / 1680)) = true) : False := by
  obtain ⟨h1, h7, h9, h15⟩ := targetsForS6_sound hS6_16 hp5_24 hp6_24 h16
  set b := 1680 * (p5 / 1680)
  set r := p5 % 1680
  have hbr : b + r = p5 := Nat.div_add_mod p5 1680
  have hr_lt : r < 1680 := Nat.mod_lt p5 (by decide)
  have hr24 : r % 24 = 17 ∨ r % 24 = 23 := by
    rwa [show r % 24 = p5 % 24 from Nat.mod_mod_of_dvd p5 (by decide)]
  have hr5 : r % 5 ≠ 0 := by
    rwa [show r % 5 = p5 % 5 from Nat.mod_mod_of_dvd p5 (by decide)]
  have hr7 : r % 7 ≠ 0 ∧ r % 7 ≠ 2 ∧ r % 7 ≠ 4 := by
    rwa [show r % 7 = p5 % 7 from Nat.mod_mod_of_dvd p5 (by decide)]
  have hp5_16 : r % 16 = p5 % 16 := Nat.mod_mod_of_dvd p5 (by decide)
  have hcases : p5 % 16 = 1 ∨ p5 % 16 = 7 ∨ p5 % 16 = 9 ∨ p5 % 16 = 15 := by
    have h8 : p5 % 8 = 1 ∨ p5 % 8 = 7 := by
      have : p5 % 8 = (p5 % 24) % 8 := (Nat.mod_mod_of_dvd p5 (by decide)).symm
      rw [this]; rcases hp5_24 with h | h <;> simp [h]
    clear hw heq h16 h1 h7 h9 h15
    omega
  set t1 := (targetsForS6 S6).1
  set t7 := (targetsForS6 S6).2.1
  set t9 := (targetsForS6 S6).2.2.1
  set t15 := (targetsForS6 S6).2.2.2
  have hchk := @wheel1680_extract A6 S6 t1 t7 t9 t15 b r hw hr_lt hr24 hr5 hr7
  set tf := if r % 16 = 1 then t1
    else if r % 16 = 7 then t7
    else if r % 16 = 9 then t9
    else t15
  have hchk' : checkP5Fast A6 S6 tf p5 = true := by
    have : checkP5Fast A6 S6 tf (b + r) = true := hchk
    rwa [hbr] at this
  rcases hcases with h | h | h | h
  · rw [show tf = t1 by simp [tf, hp5_16, h]] at hchk'
    exact checkP5Fast_sound hN6 hS6 hA6_eq hp5_ge heq (h1 h) hchk'
  · rw [show tf = t7 by simp [tf, hp5_16, h]] at hchk'
    exact checkP5Fast_sound hN6 hS6 hA6_eq hp5_ge heq (h7 h) hchk'
  · rw [show tf = t9 by simp [tf, hp5_16, h]] at hchk'
    exact checkP5Fast_sound hN6 hS6 hA6_eq hp5_ge heq (h9 h) hchk'
  · rw [show tf = t15 by simp [tf, hp5_16, h]] at hchk'
    exact checkP5Fast_sound hN6 hS6 hA6_eq hp5_ge heq (h15 h) hchk'

end UALBF.QPN.Div15Mixed
