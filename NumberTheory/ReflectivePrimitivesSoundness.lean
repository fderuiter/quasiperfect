import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.Basic
import NumberTheory.ReflectivePrimitives
/-!
# Soundness Proofs for Shared Reflective Primitives (Layer 1)

Proves normalization and soundness theorems for the zero-Mathlib pure-`Init` primitives
defined in `NumberTheory.ReflectivePrimitives`.

Strictly Layer 1: contains ZERO `IsQuasiperfect` hypotheses and ZERO `UALBF.QPN.*` imports.
Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace NumberTheory.ReflectivePrimitives

/-! ### Part 1: Pure-Init Primitive Normalization Lemmas -/

lemma cond_eq_ite {α : Type*} (b : Bool) (t e : α) :
    cond b t e = if b = true then t else e := by
  cases b <;> rfl

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

lemma nat_beq_eq_beq (a b : ℕ) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

lemma nat_ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

lemma nat_blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

/-! ### Part 2: Soundness of Primality and Compositeness Checks -/

lemma not_prime_of_checkDiv6 {n d : ℕ} (hd : 2 ≤ d) (h : checkDiv6 n d = true) : ¬ n.Prime := by
  unfold checkDiv6 at h
  simp only [cond_eq_ite, nat_add_eq, nat_mul_eq, nat_mod_eq] at h
  by_cases hlt : n < d * d
  · simp [hlt] at h
  · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
    by_cases hm1 : n % d = 0
    · simp only [Nat.beq_eq, hm1, ↓reduceIte, Nat.blt_eq] at h
      intro hp
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hm1
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · simp only [Nat.beq_eq, hm1, ↓reduceIte] at h
      by_cases hm2 : n % (d + 2) = 0
      · simp only [hm2, ↓reduceIte, Nat.blt_eq] at h
        intro hp
        have hdvd : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero hm2
        rcases hp.eq_one_or_self_of_dvd (d + 2) hdvd with h1 | hself <;> omega
      · simp [hm2] at h

lemma not_prime_of_hasDivTree {n k d : ℕ} (hd : 2 ≤ d) (h : hasDivTree n k d = true) :
    ¬ n.Prime := by
  induction k generalizing d with
  | zero => exact not_prime_of_checkDiv6 hd h
  | succ k ih =>
    unfold hasDivTree at h
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq] at h
    by_cases hlt : n < d * d
    · simp [hlt] at h
    · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
      cases h1 : hasDivTree n k d
      · rw [h1] at h
        exact ih (by omega) h
      · exact ih hd h1

lemma not_prime_of_isComposite {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  unfold isComposite at h
  simp only [cond_eq_ite, nat_mod_eq] at h
  by_cases h1 : n ≤ 1
  · intro hp; have := hp.two_le; omega
  · simp only [Nat.ble_eq, h1, ↓reduceIte] at h
    by_cases h2 : n = 2
    · simp [h2] at h
    · simp only [Nat.beq_eq, h2, ↓reduceIte] at h
      by_cases hm2 : n % 2 = 0
      · intro hp
        rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm2) with h' | h' <;> omega
      · simp only [hm2, ↓reduceIte] at h
        by_cases h3 : n = 3
        · simp [h3] at h
        · simp only [h3, ↓reduceIte] at h
          by_cases hm3 : n % 3 = 0
          · intro hp
            rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm3) with h' | h' <;> omega
          · simp only [hm3, ↓reduceIte] at h
            exact not_prime_of_hasDivTree (by omega) h

lemma not_prime_of_isSmallComp {n : ℕ} (h : isSmallComp n = true) : ¬ n.Prime := by
  unfold isSmallComp at h
  simp only [cond_eq_ite, nat_mod_eq] at h
  by_cases h13 : n ≤ 13
  · simp [h13] at h
  · simp only [Nat.ble_eq, h13, ↓reduceIte] at h
    intro hp
    have hge : 14 ≤ n := by omega
    by_cases m2 : n % 2 = 0
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero m2) with h' | h' <;> omega
    · simp only [Nat.beq_eq, m2, ↓reduceIte] at h
      by_cases m3 : n % 3 = 0
      · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero m3) with h' | h' <;> omega
      · simp only [m3, ↓reduceIte] at h
        by_cases m5 : n % 5 = 0
        · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero m5) with h' | h' <;> omega
        · simp only [m5, ↓reduceIte] at h
          by_cases m7 : n % 7 = 0
          · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero m7) with h' | h' <;> omega
          · simp only [m7, ↓reduceIte] at h
            by_cases m11 : n % 11 = 0
            · rcases hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero m11) with h' | h' <;> omega
            · simp only [m11, ↓reduceIte] at h
              have m13 : n % 13 = 0 := by simpa using h
              rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero m13) with h' | h' <;> omega

lemma noDivRange_sound {n k d x : ℕ}
    (h : noDivRange n k d = true)
    (hx_lo : d ≤ x) (hx_hi : x < d + 2 ^ k) (hx_sq : x * x ≤ n) :
    n % x ≠ 0 := by
  induction k generalizing d with
  | zero =>
    unfold noDivRange at h
    simp only [cond_eq_ite, nat_mul_eq, nat_mod_eq] at h
    have hx_eq : x = d := by omega
    subst hx_eq
    have hnot : ¬ (n < x * x) := by omega
    simp only [Nat.blt_eq, hnot, ↓reduceIte] at h
    intro hm
    simp [hm] at h
  | succ k ih =>
    unfold noDivRange at h
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq] at h
    have hnot : ¬ (n < d * d) := by nlinarith
    simp only [Nat.blt_eq, hnot, ↓reduceIte] at h
    cases h1 : noDivRange n k d
    · rw [h1] at h; cases h
    · rw [h1] at h
      have hshift : Nat.shiftLeft 1 k = 2 ^ k := by
        simp [Nat.shiftLeft_eq]
      rw [hshift] at h
      by_cases hlt : x < d + 2 ^ k
      · exact ih h1 hx_lo hlt
      · exact ih h (by omega) (by rw [pow_succ] at hx_hi; omega)

lemma noDivRange_complete {p : ℕ} (hp : p.Prime) (k d : ℕ) (hd : 2 ≤ d) :
    noDivRange p k d = true := by
  induction k generalizing d with
  | zero =>
    unfold noDivRange
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq, nat_beq_eq_beq, nat_mod_eq]
    split
    · rfl
    · rename_i hge
      simp only [decide_eq_true_eq, not_lt] at hge
      have hnot_dvd : ¬ (d ∣ p) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp
        · omega
        · subst hdp
          have := hp.two_le
          nlinarith
      have hmod : (p % d == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0
        exact hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
      simp [hmod]
  | succ k' ih =>
    unfold noDivRange
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
    split
    · rfl
    · rw [cond_eq_ite]
      have h1 := ih d hd
      have h2 := ih (Nat.add d (Nat.shiftLeft 1 k')) (by rw [nat_add_eq]; omega)
      rw [h1, if_pos rfl]
      exact h2

lemma noDivisorFrom_sound {n d fuel x : ℕ}
    (h : noDivisorFrom n d fuel = true)
    (hx_lo : d ≤ x) (hx_hi : x < d + fuel) (hx_sq : x * x ≤ n) :
    n % x ≠ 0 := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
    unfold noDivisorFrom at h
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq, nat_mod_eq] at h
    have hnot : ¬ (n < d * d) := by nlinarith
    simp only [Nat.blt_eq, hnot, ↓reduceIte] at h
    by_cases hmd : n % d = 0
    · simp [hmd] at h
    · simp only [Nat.beq_eq, hmd, ↓reduceIte] at h
      by_cases hxeq : x = d
      · subst hxeq; exact hmd
      · exact ih h (by omega) (by omega)

lemma prime_of_isPrimeBool {q : ℕ} (h : isPrimeBool q = true) : q.Prime := by
  unfold isPrimeBool at h
  simp only [cond_eq_ite, nat_mul_eq] at h
  by_cases h1 : q ≤ 1
  · simp [h1] at h
  · simp only [Nat.ble_eq, h1, ↓reduceIte] at h
    by_cases h2 : q = 2
    · subst h2; exact Nat.prime_two
    · simp only [Nat.beq_eq, h2, ↓reduceIte] at h
      rw [Nat.prime_def_lt']
      refine ⟨by omega, ?_⟩
      intro m hm2 hmq hdvd
      have hdiv_small : ∃ t, 2 ≤ t ∧ t < q ∧ t * t ≤ q ∧ q % t = 0 := by
        by_cases hmsq : m * m ≤ q
        · exact ⟨m, hm2, hmq, hmsq, Nat.mod_eq_zero_of_dvd hdvd⟩
        · obtain ⟨k, hk⟩ := hdvd
          have hk2 : 2 ≤ k := by
            by_contra hklt
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> simp at hk <;> omega
          have hksq : k * k ≤ q := by nlinarith
          have hkq : k < q := by nlinarith
          exact ⟨k, hk2, hkq, hksq, Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩⟩
      obtain ⟨t, ht2, htq, htsq, htmod⟩ := hdiv_small
      by_cases hlt : q < 1026 * 1026
      · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
        have htbig : t < 2 + 2 ^ 10 := by nlinarith
        exact noDivRange_sound h ht2 htbig htsq htmod
      · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
        exact noDivisorFrom_sound h ht2 (by omega) htsq htmod

lemma isPrimeBool_complete {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  unfold isPrimeBool
  rw [cond_eq_ite, nat_ble_eq_decide]
  have hp2 : 2 ≤ p := hp.two_le
  have hnot1 : ¬ (p ≤ 1) := by omega
  simp only [decide_eq_true_eq, hnot1, ↓reduceIte]
  rw [cond_eq_ite, nat_beq_eq_beq]
  by_cases h2 : p = 2
  · simp [h2]
  · simp only [beq_iff_eq, h2, ↓reduceIte]
    rw [cond_eq_ite, nat_blt_eq_decide]
    split
    · exact noDivRange_complete hp 10 2 (by decide)
    · suffices ∀ d fuel, 2 ≤ d → noDivisorFrom p d fuel = true from this 2 p (by omega)
      intro d fuel
      induction fuel generalizing d with
      | zero => intro _; rfl
      | succ fuel' ih =>
        intro hd
        unfold noDivisorFrom
        rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
        split
        · rfl
        · rename_i hge
          simp only [decide_eq_true_eq, not_lt] at hge
          have hnot_dvd : ¬ (d ∣ p) := by
            intro hdvd
            rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp
            · omega
            · subst hdp; nlinarith
          have hmod : p % d ≠ 0 := fun h0 => hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
          rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq]
          simp only [beq_iff_eq, hmod, ↓reduceIte, nat_add_eq]
          exact ih (d + 1) (by omega)

lemma isPrimeSmall_sound (n : ℕ) (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  rw [cond_eq_ite, nat_blt_eq_decide] at h
  split at h
  · simp at h
  · rename_i hge2
    simp only [decide_eq_true_eq, not_lt] at hge2
    rw [cond_eq_ite, nat_blt_eq_decide] at h
    split at h
    · rename_i hsmall
      simp only [decide_eq_true_eq] at hsmall
      have hprime : isPrimeBool n = true := by
        unfold isPrimeBool
        rw [cond_eq_ite, nat_ble_eq_decide]
        have hnot1 : ¬ (n ≤ 1) := by omega
        simp only [decide_eq_true_eq, hnot1, ↓reduceIte]
        rw [cond_eq_ite, nat_beq_eq_beq]
        by_cases h2 : n = 2
        · simp [h2]
        · simp only [beq_iff_eq, h2, ↓reduceIte]
          rw [cond_eq_ite, nat_blt_eq_decide]
          simp only [decide_eq_true_eq, hsmall, ↓reduceIte]
          exact h
      exact prime_of_isPrimeBool hprime
    · simp at h

/-! ### Part 3: Soundness of Modular Exponentiation and List Helpers -/

lemma modPowAux_sound (m fuel b e acc : ℕ) (hm : 0 < m)
    (hacc : acc < m) (he : e < 2 ^ fuel) :
    modPowAux m fuel b e acc = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowAux, Nat.mod_eq_of_lt hacc]
  | succ fuel' ih =>
    unfold modPowAux
    rw [cond_eq_ite, nat_beq_eq_beq]
    split
    · rename_i he0
      simp only [beq_iff_eq] at he0
      subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · rename_i hne0
      have he_half : e / 2 < 2 ^ fuel' := by
        have : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by ring
        omega
      set acc' := cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc
      have hacc' : acc' < m := by
        dsimp [acc']
        rw [cond_eq_ite]
        split
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2) acc' hacc' he_half]
      have hpow_b : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        calc (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := (Nat.pow_mod _ _ _).symm
          _ = (b ^ 2) ^ (e / 2) % m := by rw [pow_two]
          _ = b ^ (2 * (e / 2)) % m := by rw [← pow_mul]
      dsimp [acc']
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_div_eq]
      split
      · rename_i hodd
        simp only [beq_iff_eq] at hodd
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        have hbpow : b * b ^ (2 * (e / 2)) = b ^ e := by
          rw [← pow_succ', ← he_eq]
        calc (acc * b % m * ((b * b % m) ^ (e / 2))) % m
            = ((acc * b % m) % m * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = ((acc * b % m) * (b ^ (2 * (e / 2)) % m)) % m := by rw [Nat.mod_mod, hpow_b]
          _ = (acc * b * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * (b * b ^ (2 * (e / 2)))) % m := by rw [mul_assoc]
          _ = (acc * b ^ e) % m := by rw [hbpow]
      · rename_i heven
        simp only [beq_iff_eq] at heven
        have he_eq : e = 2 * (e / 2) := by omega
        calc (acc * ((b * b % m) ^ (e / 2))) % m
            = (acc % m * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = (acc % m * (b ^ (2 * (e / 2)) % m)) % m := by rw [hpow_b]
          _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by rw [← he_eq]

lemma modPow_sound (b e m : ℕ) (hm : 1 < m) :
    modPow b e m = b ^ e % m := by
  unfold modPow
  rw [cond_eq_ite, nat_beq_eq_beq]
  have hm0 : (m == 0) = false := by simp; omega
  rw [if_neg (by simp [hm0])]
  have h1lt : 1 % m < m := Nat.mod_lt 1 (by omega)
  have hlog : e < 2 ^ (Nat.log2 e + 1) := by
    by_cases he : e = 0
    · subst he; norm_num
    · exact Nat.lt_log2_self
  rw [nat_add_eq, nat_mod_eq, nat_mod_eq,
    modPowAux_sound m (Nat.log2 e + 1) (b % m) e (1 % m) (by omega) h1lt hlog]
  rw [Nat.mod_eq_of_lt hm, one_mul, ← Nat.pow_mod]

lemma prodPrimePows_mem_dvd (factors : List (ℕ × ℕ)) (q : ℕ) (hq : q.Prime)
    (hdvd : q ∣ prodPrimePows factors)
    (hall : ∀ pe ∈ factors, pe.1.Prime) :
    ∃ pe ∈ factors, pe.1 = q := by
  induction factors with
  | nil =>
    simp [prodPrimePows] at hdvd
    exact absurd hdvd hq.ne_one
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [prodPrimePows, nat_mul_eq, nat_pow_eq] at hdvd
    rcases hq.dvd_mul.mp hdvd with hd1 | hd2
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow hd1
      have hp : p.Prime := hall (p, e) (by simp)
      have heq : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
      exact ⟨(p, e), by simp, heq.symm⟩
    · obtain ⟨pe', hmem, hpeq⟩ := ih hd2 (fun x hx => hall x (by simp [hx]))
      exact ⟨pe', by simp [hmem], hpeq⟩

lemma prodList_pos {qs : List ℕ} (hqs : ∀ q ∈ qs, 0 < q) : 0 < prodList qs := by
  induction qs with
  | nil => simp [prodList]
  | cons a as ih =>
    have ha := hqs a (List.mem_cons_self ..)
    unfold prodList
    simp only [nat_mul_eq]
    exact Nat.mul_pos ha (ih fun q hq => hqs q (List.mem_cons_of_mem _ hq))

lemma prodPredList_pos {qs : List ℕ} (hqs : ∀ q ∈ qs, 2 ≤ q) : 0 < prodPredList qs := by
  induction qs with
  | nil => simp [prodPredList]
  | cons a as ih =>
    have ha := hqs a (List.mem_cons_self ..)
    unfold prodPredList
    simp only [nat_sub_eq, nat_mul_eq]
    exact Nat.mul_pos (by omega) (ih fun q hq => hqs q (List.mem_cons_of_mem _ hq))

lemma memNat_iff {x : ℕ} {l : List ℕ} : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y ys ih =>
    unfold memNat
    simp only [cond_eq_ite]
    by_cases h : x = y
    · subst h; simp
    · simp [h, ih]

lemma sigmaPP_eq_sigma {p e : ℕ} (hp : p.Prime) : sigmaPP p e = sigma (p ^ e) := by
  have hgeom : sigma (p ^ e) = ∑ k ∈ Finset.range (e + 1), p ^ k := by
    unfold sigma
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    rfl
  have hmul : sigma (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
    rw [hgeom]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpow : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp1
    zify [hp1, hpow]
    have h := geom_sum_mul (p : ℤ) (e + 1)
    linarith
  have hp_sub : 0 < p - 1 := by have := hp.two_le; omega
  unfold sigmaPP
  simp only [nat_div_eq, nat_sub_eq, nat_pow_eq, nat_add_eq]
  rw [← hmul, Nat.mul_div_cancel _ hp_sub]

/-! ### Part 4: Binary Search Tree (`BTree`) Membership and Soundness Lemmas -/

/-- Every value returned by `lookupBTree` belongs to `btreeToList t`. -/
theorem lookupBTree_mem_toList {α : Type} {x : Nat} {t : BTree α} {v : α}
    (h : lookupBTree x t = some v) : v ∈ btreeToList t := by
  induction t with
  | empty => simp [lookupBTree] at h
  | node k w l r ihl ihr =>
    unfold lookupBTree at h
    simp only [cond_eq_ite] at h
    split at h
    · cases h
      simp [btreeToList]
    · split at h
      · simp [btreeToList, ihl h]
      · simp [btreeToList, ihr h]

/-- Equivalence between structural `BTreeAll P t` and membership in `btreeToList t`. -/
theorem btreeAll_iff_mem_toList {α : Type} {P : α → Prop} {t : BTree α} :
    BTreeAll P t ↔ ∀ v ∈ btreeToList t, P v := by
  constructor
  · intro hall
    induction hall with
    | empty => intro _ hmem; simp [btreeToList] at hmem
    | node hv _ _ ihl ihr =>
      intro u hmem
      simp only [btreeToList, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hl | rfl) | hr
      · exact ihl u hl
      · exact hv
      · exact ihr u hr
  · intro hmem
    induction t with
    | empty => exact .empty
    | node k w l r ihl ihr =>
      refine .node ?_ ?_ ?_
      · exact hmem w (by simp [btreeToList])
      · exact ihl (fun u hu => hmem u (by simp [btreeToList, hu]))
      · exact ihr (fun u hu => hmem u (by simp [btreeToList, hu]))

/-- Soundness of `lookupBTree`: if `BTreeAll P t` and `lookupBTree x t = some v`, then `P v`. -/
theorem lookupBTree_sound {α : Type} {P : α → Prop} {x : Nat} {t : BTree α} {v : α}
    (hall : BTreeAll P t) (h : lookupBTree x t = some v) : P v :=
  (btreeAll_iff_mem_toList.mp hall) v (lookupBTree_mem_toList h)

end NumberTheory.ReflectivePrimitives
