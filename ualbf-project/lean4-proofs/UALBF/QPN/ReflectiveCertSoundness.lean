import UALBF.QPN.ReflectiveCertCore
import UALBF.QPN.HagisCohen

/-!
# Shared Soundness Proofs for Reflective QPN Certificate Verifiers

Proves soundness of the pure-kernel `Nat`/`Bool` certificate primitives defined in
`UALBF.QPN.ReflectiveCertCore`, parameterized by:
- `RemMode` (`.le` for `card ≤ rem`, `.eq` for `card = rem`) in `ValidState`
- `allowOddSpecial : Bool` (whether `.oddSpecial` last-prime witnesses are enabled)

Zero `sorry`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.ReflectiveCert

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.HagisCohen
open UALBF.Engine.SieveSoundness

/-! ### Part 1: Primitive Normalization & Structural Equality Helpers -/

lemma cond_eq_ite {α : Type} (b : Bool) (t e : α) :
    cond b t e = if b = true then t else e := by
  cases b <;> rfl

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

lemma beqEntry_eq {a b : Entry} (h : beqEntry a b = true) : a = b := by
  cases a with
  | mk ap ae af =>
    cases b with
    | mk bp be bf =>
      unfold beqEntry at h
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl

lemma beqEntries_eq {xs ys : List Entry} (h : beqEntries xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [beqEntries] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [beqEntries] at h
    | cons b bs =>
      unfold beqEntries at h
      simp only [Bool.and_eq_true] at h
      rw [beqEntry_eq h.1, ih h.2]

lemma beqState_eq {a b : PartitionState} (h : beqState a b = true) : a = b := by
  cases a with
  | mk aes al ar =>
    cases b with
    | mk bes bl br =>
      unfold beqState at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨⟨hes, rfl⟩, rfl⟩
      rw [beqEntries_eq hes]

/-! ### Part 2: Soundness of Kernel Primality and Compositeness Checks -/

lemma not_prime_of_checkDiv6 {n d : ℕ} (hd : 2 ≤ d) (h : checkDiv6 n d = true) : ¬ n.Prime := by
  unfold checkDiv6 at h
  simp only [cond_eq_ite, nat_add_eq, nat_mul_eq, nat_mod_eq] at h
  by_cases hlt : n < d * d
  · simp [hlt] at h
  · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
    by_cases hm1 : n % d = 0
    · simp only [Nat.beq_eq, hm1, ↓reduceIte, Nat.blt_eq] at h
      intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm1) with h1 | hself <;> omega
    · simp only [Nat.beq_eq, hm1, ↓reduceIte] at h
      by_cases hm2 : n % (d + 2) = 0
      · simp only [hm2, ↓reduceIte, Nat.blt_eq] at h
        intro hp
        rcases hp.eq_one_or_self_of_dvd (d + 2) (Nat.dvd_of_mod_eq_zero hm2) with h1 | hself <;> omega
      · simp [hm2] at h

lemma not_prime_of_hasDivTree {n k d : ℕ} (hd : 2 ≤ d) (h : hasDivTree n k d = true) :
    ¬ n.Prime := by
  induction k generalizing d with
  | zero =>
    unfold hasDivTree at h
    simp only [cond_eq_ite, nat_add_eq, nat_mod_eq] at h
    by_cases hm1 : n % d = 0
    · simp only [Nat.beq_eq, hm1, ↓reduceIte, Nat.blt_eq] at h
      intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm1) with h1 | hself <;> omega
    · simp only [Nat.beq_eq, hm1, ↓reduceIte] at h
      by_cases hm2 : n % (d + 2) = 0
      · simp only [hm2, ↓reduceIte, Nat.blt_eq] at h
        intro hp
        rcases hp.eq_one_or_self_of_dvd (d + 2) (Nat.dvd_of_mod_eq_zero hm2) with h1 | hself <;> omega
      · simp [hm2] at h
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

lemma prime_of_isPrimeCheck {q : ℕ} (h : isPrimeCheck q = true) : q.Prime := by
  unfold isPrimeCheck at h
  simp only [cond_eq_ite, nat_mul_eq] at h
  by_cases h1 : q ≤ 1
  · simp [h1] at h
  · simp only [Nat.ble_eq, h1, ↓reduceIte] at h
    by_cases h2 : q = 2
    · subst h2; exact Nat.prime_two
    · simp only [Nat.beq_eq, h2, ↓reduceIte] at h
      by_cases hbig : 1026 * 1026 ≤ q
      · simp [hbig] at h
      · simp only [hbig, ↓reduceIte] at h
        rw [Nat.prime_def_lt']
        refine ⟨by omega, ?_⟩
        intro m hm2 hmq hdvd
        by_cases hmsq : m * m ≤ q
        · have hmbig : m < 2 + 2 ^ 10 := by nlinarith
          exact noDivRange_sound h hm2 hmbig hmsq (Nat.mod_eq_zero_of_dvd hdvd)
        · obtain ⟨k, hk⟩ := hdvd
          have hk2 : 2 ≤ k := by
            by_contra hklt
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> simp at hk <;> omega
          have hksq : k * k ≤ q := by nlinarith
          have hkbig : k < 2 + 2 ^ 10 := by nlinarith
          exact noDivRange_sound h hk2 hkbig hksq (Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩)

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

/-! ### Part 3: ValidEntries, Parameterized ValidState, and Product Bounds -/

lemma sigmaPP_eq_sigma {p e : ℕ} (hp : p.Prime) : sigmaPP p e = sigma (p ^ e) := by
  unfold sigmaPP
  exact (sigma_pp_div hp).symm

def ValidEntries (N : ℕ) (es : List Entry) : Prop :=
  (es.map Entry.p).Nodup ∧
  ∀ x ∈ es, x.p ∈ N.primeFactors ∧ x.e ≤ N.factorization x.p ∧
    (x.fixed = true → N.factorization x.p = x.e)

inductive RemMode where
  | le
  | eq

def RemMode.holds : RemMode → ℕ → ℕ → Prop
  | .le, c, r => c ≤ r
  | .eq, c, r => c = r

structure ValidState (mode : RemMode) (N : ℕ) (st : PartitionState) : Prop where
  entries_valid : ValidEntries N st.entries
  entries_le_last : ∀ x ∈ st.entries, x.p ≤ st.lastP
  all_covered : ∀ p ∈ N.primeFactors, p ∈ (st.entries.map Entry.p).toFinset ∨ st.lastP < p
  rem_ok : mode.holds (N.primeFactors \ (st.entries.map Entry.p).toFinset).card st.rem

lemma validState_rem_le {mode : RemMode} {N : ℕ} {st : PartitionState}
    (hs : ValidState mode N st) :
    (N.primeFactors \ (st.entries.map Entry.p).toFinset).card ≤ st.rem := by
  cases mode with
  | le => exact hs.rem_ok
  | eq => exact le_of_eq hs.rem_ok

lemma validEntries_subset {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    (es.map Entry.p).toFinset ⊆ N.primeFactors := by
  intro p hp
  rw [List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨x, hx, rfl⟩
  exact (h.2 x hx).1

lemma validEntries_bounds {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    0 < lDenOf es ∧
    0 < uDenOf es ∧
    lDenOf es ≤ prodPow N (es.map Entry.p).toFinset ∧
    lNumOf es * prodPow N (es.map Entry.p).toFinset ≤
      lDenOf es * prodSigma N (es.map Entry.p).toFinset ∧
    prodSigma N (es.map Entry.p).toFinset * uDenOf es ≤
      prodPow N (es.map Entry.p).toFinset * uNumOf es := by
  induction es with
  | nil =>
    simp [lDenOf, uDenOf, lNumOf, uNumOf, prodPow, prodSigma]
  | cons x xs ih =>
    have hnodup : x.p ∉ xs.map Entry.p ∧ (xs.map Entry.p).Nodup := by
      simpa using h.1
    have hx := h.2 x (List.mem_cons_self ..)
    have hxs : ValidEntries N xs := ⟨hnodup.2, fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨hld_pos, hud_pos, hld_le, hlo, hhi⟩ := ih hxs
    have hprime : x.p.Prime := Nat.prime_of_mem_primeFactors hx.1
    have hx_not_mem : x.p ∉ (xs.map Entry.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hset : ((x :: xs).map Entry.p).toFinset = insert x.p (xs.map Entry.p).toFinset := by
      simp [List.toFinset_cons]
    have hP_eq : prodPow N ((x :: xs).map Entry.p).toFinset =
        x.p ^ (N.factorization x.p) * prodPow N (xs.map Entry.p).toFinset := by
      rw [hset, prodPow, Finset.prod_insert hx_not_mem]; rfl
    have hS_eq : prodSigma N ((x :: xs).map Entry.p).toFinset =
        sigma (x.p ^ (N.factorization x.p)) * prodSigma N (xs.map Entry.p).toFinset := by
      rw [hset, prodSigma, Finset.prod_insert hx_not_mem]; rfl
    have hpe_pos : 0 < x.p ^ x.e := Nat.pow_pos hprime.pos
    have hpm1_pos : 0 < x.p - 1 := by have := hprime.two_le; omega
    have hpe_le : x.p ^ x.e ≤ x.p ^ (N.factorization x.p) :=
      Nat.pow_le_pow_right hprime.pos hx.2.1
    have hsig_mono : sigmaPP x.p x.e * x.p ^ (N.factorization x.p) ≤
        x.p ^ x.e * sigma (x.p ^ (N.factorization x.p)) := by
      rw [sigmaPP_eq_sigma hprime]
      exact sigma_pp_mono hprime hx.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.mul_pos hpe_pos hld_pos
    · unfold uDenOf
      cases x.fixed
      · exact Nat.mul_pos hpm1_pos hud_pos
      · exact Nat.mul_pos hpe_pos hud_pos
    · rw [hP_eq]; exact Nat.mul_le_mul hpe_le hld_le
    · rw [hP_eq, hS_eq]
      change (sigmaPP x.p x.e * lNumOf xs) *
          (x.p ^ (N.factorization x.p) * prodPow N (xs.map Entry.p).toFinset) ≤
        (x.p ^ x.e * lDenOf xs) *
          (sigma (x.p ^ (N.factorization x.p)) * prodSigma N (xs.map Entry.p).toFinset)
      calc (sigmaPP x.p x.e * lNumOf xs) *
            (x.p ^ (N.factorization x.p) * prodPow N (xs.map Entry.p).toFinset)
          = (sigmaPP x.p x.e * x.p ^ (N.factorization x.p)) *
            (lNumOf xs * prodPow N (xs.map Entry.p).toFinset) := by ring
        _ ≤ (x.p ^ x.e * sigma (x.p ^ (N.factorization x.p))) *
            (lDenOf xs * prodSigma N (xs.map Entry.p).toFinset) := Nat.mul_le_mul hsig_mono hlo
        _ = (x.p ^ x.e * lDenOf xs) *
            (sigma (x.p ^ (N.factorization x.p)) * prodSigma N (xs.map Entry.p).toFinset) := by ring
    · rw [hP_eq, hS_eq]
      unfold uDenOf uNumOf
      simp only [cond_eq_ite, nat_sub_eq, nat_mul_eq, nat_pow_eq]
      cases hf : x.fixed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heul : sigma (x.p ^ (N.factorization x.p)) * (x.p - 1) ≤
            x.p ^ (N.factorization x.p) * x.p := le_of_lt (sigma_pp_lt_euler hprime)
        calc (sigma (x.p ^ (N.factorization x.p)) * prodSigma N (xs.map Entry.p).toFinset) *
              ((x.p - 1) * uDenOf xs)
            = (sigma (x.p ^ (N.factorization x.p)) * (x.p - 1)) *
              (prodSigma N (xs.map Entry.p).toFinset * uDenOf xs) := by ring
          _ ≤ (x.p ^ (N.factorization x.p) * x.p) *
              (prodPow N (xs.map Entry.p).toFinset * uNumOf xs) := Nat.mul_le_mul heul hhi
          _ = (x.p ^ (N.factorization x.p) * prodPow N (xs.map Entry.p).toFinset) *
              (x.p * uNumOf xs) := by ring
      · simp only [↓reduceIte]
        have heq := hx.2.2 hf
        rw [sigmaPP_eq_sigma hprime, heq]
        calc (sigma (x.p ^ x.e) * prodSigma N (xs.map Entry.p).toFinset) *
              (x.p ^ x.e * uDenOf xs)
            = (sigma (x.p ^ x.e) * x.p ^ x.e) *
              (prodSigma N (xs.map Entry.p).toFinset * uDenOf xs) := by ring
          _ ≤ (sigma (x.p ^ x.e) * x.p ^ x.e) *
              (prodPow N (xs.map Entry.p).toFinset * uNumOf xs) := Nat.mul_le_mul_left _ hhi
          _ = (x.p ^ x.e * prodPow N (xs.map Entry.p).toFinset) *
              (sigma (x.p ^ x.e) * uNumOf xs) := by ring

lemma validEntries_lDen_le_N {N : ℕ} (h_qpn : IsQuasiperfect N)
    {es : List Entry} (h : ValidEntries N es) : lDenOf es ≤ N := by
  have hsub := validEntries_subset h
  have hle := (validEntries_bounds h).2.2.1
  have hsplit := prodPow_split h_qpn.1.ne' hsub
  have hR_pos := prodPow_pos (N.primeFactors \ (es.map Entry.p).toFinset) Finset.sdiff_subset
  have hP_le : prodPow N (es.map Entry.p).toFinset ≤ N := by
    calc prodPow N (es.map Entry.p).toFinset
        ≤ prodPow N (es.map Entry.p).toFinset *
          prodPow N (N.primeFactors \ (es.map Entry.p).toFinset) :=
          Nat.le_mul_of_pos_right _ hR_pos
      _ = N := hsplit.symm
  exact le_trans hle hP_le

lemma validState_tail_gt {mode : RemMode} {N : ℕ} {st : PartitionState}
    (hs : ValidState mode N st) {p : ℕ}
    (hp : p ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset) : st.lastP < p := by
  rw [Finset.mem_sdiff] at hp
  rcases hs.all_covered p hp.1 with hmem | hgt
  · exact absurd hmem hp.2
  · exact hgt

lemma hasPrime_sound {N q : ℕ} {es : List Entry} (hv : ValidEntries N es)
    (h : hasPrime q es = true) : q ∈ N.primeFactors := by
  induction es with
  | nil => simp [hasPrime] at h
  | cons x xs ih =>
    unfold hasPrime at h
    simp only [cond_eq_ite] at h
    by_cases hq : x.p = q
    · subst hq; exact (hv.2 x (List.mem_cons_self ..)).1
    · simp only [Nat.beq_eq, hq, ↓reduceIte] at h
      have hxs : ValidEntries N xs :=
        ⟨(List.nodup_cons.mp hv.1).2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
      exact ih hxs h

lemma updateEntry_valid {N idx e' : ℕ} {f' : Bool} {es : List Entry} {x : Entry}
    (hv : ValidEntries N es) (hget : es[idx]? = some x)
    (he' : e' ≤ N.factorization x.p) (hf' : f' = true → N.factorization x.p = e') :
    ValidEntries N (updateEntry idx e' f' es) ∧
    ((updateEntry idx e' f' es).map Entry.p = es.map Entry.p) ∧
    (∀ y ∈ updateEntry idx e' f' es, ∃ z ∈ es, y.p = z.p) := by
  induction es generalizing idx with
  | nil => simp at hget
  | cons a as ih =>
    cases idx with
    | zero =>
      simp at hget
      subst hget
      have hmap : (updateEntry 0 e' f' (a :: as)).map Entry.p = (a :: as).map Entry.p := rfl
      refine ⟨⟨by rw [hmap]; exact hv.1, ?_⟩, hmap, ?_⟩
      · intro y hy
        simp only [updateEntry, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨(hv.2 a (List.mem_cons_self ..)).1, he', hf'⟩
        · exact hv.2 y (List.mem_cons_of_mem _ hy)
      · intro y hy
        simp only [updateEntry, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨a, List.mem_cons_self .., rfl⟩
        · exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
    | succ i =>
      simp at hget
      have hnodup := List.nodup_cons.mp hv.1
      have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
      obtain ⟨hv', hmap', hmem'⟩ := ih has hget
      have hmap : (updateEntry (i + 1) e' f' (a :: as)).map Entry.p = (a :: as).map Entry.p := by
        simp [updateEntry, hmap']
      refine ⟨⟨by rw [hmap]; exact hv.1, ?_⟩, hmap, ?_⟩
      · intro y hy
        simp only [updateEntry, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hv.2 y (List.mem_cons_self ..)
        · exact hv'.2 y hy
      · intro y hy
        simp only [updateEntry, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨y, List.mem_cons_self .., rfl⟩
        · obtain ⟨z, hz, hzp⟩ := hmem' y hy
          exact ⟨z, List.mem_cons_of_mem _ hz, hzp⟩

lemma updateEntry_validState {mode : RemMode} {N idx e' : ℕ} {f' : Bool}
    {st : PartitionState} {x : Entry}
    (hs : ValidState mode N st) (hget : st.entries[idx]? = some x)
    (he' : e' ≤ N.factorization x.p) (hf' : f' = true → N.factorization x.p = e') :
    ValidState mode N { st with entries := updateEntry idx e' f' st.entries } := by
  obtain ⟨hv', hmap', hmem'⟩ := updateEntry_valid hs.entries_valid hget he' hf'
  exact ⟨hv',
    fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
    by rw [hmap']; exact hs.all_covered,
    by rw [hmap']; exact hs.rem_ok⟩

lemma add_prime_valid {mode : RemMode} {N p eInit : ℕ} {st : PartitionState}
    (hs : ValidState mode N st)
    (hp_mem : p ∈ N.primeFactors) (hp_gt : st.lastP < p)
    (hp_min : ∀ q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset, p ≤ q)
    (he_le : eInit ≤ N.factorization p) :
    ValidState mode N
      { entries := { p := p, e := eInit, fixed := false } :: st.entries
        lastP := p
        rem := st.rem - 1 } := by
  have hp_not_mem : p ∉ st.entries.map Entry.p := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, rfl⟩
    have := hs.entries_le_last y hy
    omega
  have hp_not_fin : p ∉ (st.entries.map Entry.p).toFinset := by
    simpa [List.mem_toFinset] using hp_not_mem
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hp_not_mem, hs.entries_valid.1]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hp_mem, he_le, fun h => by cases h⟩
    · exact hs.entries_valid.2 y hy
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact le_trans (hs.entries_le_last y hy) (le_of_lt hp_gt)
  · intro q hq
    rcases hs.all_covered q hq with hmem | hgt
    · left; simp [List.toFinset_cons, hmem]
    · by_cases hqp : q = p
      · subst hqp; left; simp [List.toFinset_cons]
      · have hq_not : q ∉ (st.entries.map Entry.p).toFinset := by
          intro hm
          rw [List.mem_toFinset, List.mem_map] at hm
          rcases hm with ⟨y, hy, rfl⟩
          have := hs.entries_le_last y hy
          omega
        have hle := hp_min q (Finset.mem_sdiff.mpr ⟨hq, hq_not⟩)
        right; dsimp only; omega
  · have hset : (({ p := p, e := eInit, fixed := false } :: st.entries).map Entry.p).toFinset =
        insert p (st.entries.map Entry.p).toFinset := by simp [List.toFinset_cons]
    rw [hset]
    have hdiff_eq : N.primeFactors \ insert p (st.entries.map Entry.p).toFinset =
        (N.primeFactors \ (st.entries.map Entry.p).toFinset).erase p := by
      ext q; simp [and_left_comm]
    rw [hdiff_eq]
    have hp_in_diff : p ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset :=
      Finset.mem_sdiff.mpr ⟨hp_mem, hp_not_fin⟩
    rw [Finset.card_erase_of_mem hp_in_diff]
    cases mode with
    | le =>
      have := hs.rem_ok
      dsimp only [RemMode.holds] at this ⊢
      omega
    | eq =>
      have := hs.rem_ok
      dsimp only [RemMode.holds] at this ⊢
      rw [this]

/-! ### Part 4: Valuation, Modular, and Special Factor Soundness -/

lemma checkMod8Invalid_sound {N p k : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hcheck : checkMod8Invalid p k = true) :
    N.factorization p ≠ k := by
  intro heq
  unfold checkMod8Invalid at hcheck
  simp only [nat_mod_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcheck
  rcases hcheck with (⟨h83, h4⟩ | ⟨⟨h85, h0⟩, h6⟩) | ⟨⟨h81, h0⟩, h2⟩
  · have := qpn_exp_mod8_3 h_qpn hp h83; rw [heq] at this; simp [this] at h4
  · have := qpn_exp_mod8_5 h_qpn hp h85; rw [heq] at this
    rcases this with h' | h'
    · simp [h'] at h0
    · simp [h'] at h6
  · have := qpn_exp_mod8_1 h_qpn hp h81; rw [heq] at this
    rcases this with h' | h'
    · simp [h'] at h0
    · simp [h'] at h2

lemma checkExpWit_sound {N p k : ℕ} {es : List Entry} {w : ExpWitness}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidEntries N es) (hp : p ∈ N.primeFactors) (hk_even : 2 ∣ k)
    (hcheck : checkExpWit es p k w = true) :
    N.factorization p ≠ k := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  cases w with
  | mod8 =>
    exact checkMod8Invalid_sound h_qpn hp hcheck
  | mod3 =>
    intro heq
    unfold checkExpWit at hcheck
    simp only [nat_add_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨h3_guard, hmod3⟩ := hcheck
    have h3 : 3 ∣ N := Nat.dvd_of_mem_primeFactors (hasPrime_sound hv h3_guard)
    rcases hmod3 with ⟨hp3, hk3⟩ | hsig3
    · exact qpn_exp_mod3_rule h_qpn h3 hp hp3 (by rw [heq]; exact hk3)
    · obtain ⟨j, hj⟩ := hk_even
      have hexact : ExactValuation p (2 * j) N := by
        rw [← hj, ← heq]; exact qpn_exact_val h_qpn hp
      have hbad : sigma (p ^ (2 * j)) % 3 = 0 := by
        rw [← hj, ← sigmaPP_eq_sigma hprime]; exact hsig3
      exact rust_sieve_soundness_mod_3 h_qpn (Nat.mod_eq_zero_of_dvd h3) hprime hbad hexact
  | cattaneo q =>
    unfold checkExpWit at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcheck
    obtain ⟨⟨⟨hq_p, hq_ne2⟩, hq_mod⟩, hdvd⟩ := hcheck
    have hq_prime : q.Prime := prime_of_isPrimeBool hq_p
    have hq_odd : q ≠ 2 := by intro h; simp [h] at hq_ne2
    have h_sig_dvd : q ∣ sigma (p ^ k) := by
      rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hdvd
    exact qpn_exp_ne_of_cattaneo h_qpn hp hk_even hq_prime hq_odd hq_mod h_sig_dvd
  | coprime q =>
    unfold checkExpWit at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
    have hq_mem := hasPrime_sound hv hcheck.1
    have h_sig_dvd : q ∣ sigma (p ^ k) := by
      rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hcheck.2
    exact qpn_exp_ne_of_coprime h_qpn hp hq_mem hk_even h_sig_dvd

lemma checkEvenRange_sound {N p : ℕ} {es : List Entry}
    {wits : List (Nat × ExpWitness)}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidEntries N es) (hp : p ∈ N.primeFactors) :
    ∀ steps start, 2 ∣ start → checkEvenRange es p wits steps start = true →
      ∀ k, start ≤ k → k < start + 2 * steps → 2 ∣ k → N.factorization p ≠ k := by
  intro steps
  induction steps with
  | zero => intro start _ _ k hlo hhi _; omega
  | succ steps ih =>
    intro start h2s hcheck k hlo hhi h2k
    unfold checkEvenRange at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    cases hlu : lookupExpWit start wits with
    | none => rw [hlu] at hcheck; cases hcheck
    | some w =>
      rw [hlu] at hcheck
      simp only at hcheck
      cases hcw : checkExpWit es p start w with
      | false => rw [hcw] at hcheck; simp at hcheck
      | true =>
        rw [hcw] at hcheck
        simp only [↓reduceIte] at hcheck
        by_cases hkeq : k = start
        · subst hkeq
          exact checkExpWit_sound h_qpn hv hp h2s hcw
        · have hge : start + 2 ≤ k := by
            obtain ⟨a, rfl⟩ := h2s
            obtain ⟨b, rfl⟩ := h2k
            omega
          exact ih (start + 2) (by obtain ⟨a, rfl⟩ := h2s; exact ⟨a + 1, by ring⟩)
            hcheck k hge (by omega) h2k

lemma sigmaModList_sound {N x : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodSigma N (es.map Entry.p).toFinset % x = sigmaModList x es := by
  induction es with
  | nil => simp [prodSigma, sigmaModList, nat_mod_eq]
  | cons a as ih =>
    unfold allFixed at hfix
    simp only [Bool.and_eq_true] at hfix
    have hnodup := List.nodup_cons.mp hv.1
    have ha := hv.2 a (List.mem_cons_self ..)
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not_mem : a.p ∉ (as.map Entry.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map Entry.p).toFinset = insert a.p (as.map Entry.p).toFinset := by
      simp [List.toFinset_cons]
    have hS_eq : prodSigma N ((a :: as).map Entry.p).toFinset =
        sigma (a.p ^ (N.factorization a.p)) * prodSigma N (as.map Entry.p).toFinset := by
      rw [hset, prodSigma, Finset.prod_insert ha_not_mem]; rfl
    rw [hS_eq, Nat.mul_mod, ih has hfix.2, ha.2.2 hfix.1,
      ← sigmaPP_eq_sigma (Nat.prime_of_mem_primeFactors ha.1)]
    rfl

lemma specialFactorCount_sound {N : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allMod4OneFixed es = true) :
    ((es.map Entry.p).toFinset.filter (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2)).card =
      specialFactorCount es := by
  induction es with
  | nil => simp [specialFactorCount]
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have ha := hv.2 a (List.mem_cons_self ..)
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not_mem : a.p ∉ (as.map Entry.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map Entry.p).toFinset = insert a.p (as.map Entry.p).toFinset := by
      simp [List.toFinset_cons]
    unfold allMod4OneFixed at hfix
    simp only [cond_eq_ite, nat_mod_eq, Nat.beq_eq] at hfix
    unfold specialFactorCount
    simp only [cond_eq_ite, nat_add_eq, nat_mod_eq, Bool.and_eq_true, Nat.beq_eq]
    rw [hset, Finset.filter_insert]
    by_cases hp4 : a.p % 4 = 1
    · simp only [hp4, ↓reduceIte, Bool.and_eq_true] at hfix
      have hfeq : N.factorization a.p = a.e := ha.2.2 hfix.1
      have hih := ih has hfix.2
      rw [hfeq]
      by_cases he4 : a.e % 4 = 2
      · have hnot : a.p ∉ (as.map Entry.p).toFinset.filter
            (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2) := by
          intro hm; exact ha_not_mem (Finset.mem_filter.mp hm).1
        simp only [hp4, he4, and_self, ↓reduceIte, Finset.card_insert_of_notMem hnot, hih]
      · simp only [hp4, he4, and_false, ↓reduceIte, hih]
    · simp only [hp4, ↓reduceIte] at hfix
      have hih := ih has hfix
      simp only [hp4, false_and, ↓reduceIte, hih]

/-! ### Part 5: Abundancy, Euler Head-Tail, and Last-Prime Soundness -/

lemma isAbundantNat_sound {lNum lDen pMin : ℕ} (h : isAbundantNat lNum lDen pMin = true) :
    2 * lDen < lNum ∧ lDen < (lNum - 2 * lDen) * pMin := by
  unfold isAbundantNat at h
  simp only [cond_eq_ite, nat_sub_eq, nat_mul_eq, Nat.blt_eq] at h
  split_ifs at h with h1
  exact ⟨h1, Nat.blt_eq.mp h⟩

lemma memNat_iff {x : ℕ} {l : List ℕ} : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y ys ih =>
    unfold memNat
    simp only [cond_eq_ite]
    by_cases h : x = y
    · subst h; simp
    · simp [h, ih]

lemma checkCompOutside_sound {allowed : List ℕ} :
    ∀ steps start, checkCompOutside allowed steps start = true →
      ∀ x, start ≤ x → x < start + steps → x.Prime → x ∈ allowed := by
  intro steps
  induction steps with
  | zero => intro start _ x h1 h2 _; omega
  | succ steps ih =>
    intro start hcheck x h1 h2 hxp
    unfold checkCompOutside at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    by_cases hmem : memNat start allowed = true
    · simp only [hmem, ↓reduceIte] at hcheck
      by_cases hxeq : x = start
      · subst hxeq; exact memNat_iff.mp hmem
      · exact ih (start + 1) hcheck x (by omega) (by omega) hxp
    · simp only [hmem] at hcheck
      by_cases hcomp : isComposite start = true
      · simp only [hcomp] at hcheck
        by_cases hxeq : x = start
        · subst hxeq; exact absurd hxp (not_prime_of_isComposite hcomp)
        · exact ih (start + 1) hcheck x (by omega) (by omega) hxp
      · simp [hcomp] at hcheck

lemma allInRange_sound {lo hi : ℕ} {qs : List ℕ} (h : allInRange lo hi qs = true) :
    ∀ q ∈ qs, lo < q ∧ q < hi := by
  induction qs with
  | nil => intro q hq; simp at hq
  | cons a as ih =>
    unfold allInRange at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

lemma prodPredList_pos {qs : List ℕ} (hqs : ∀ q ∈ qs, 2 ≤ q) : 0 < prodPredList qs := by
  induction qs with
  | nil => simp [prodPredList]
  | cons a as ih =>
    have ha := hqs a (List.mem_cons_self ..)
    unfold prodPredList
    simp only [nat_sub_eq, nat_mul_eq]
    exact Nat.mul_pos (by omega) (ih fun q hq => hqs q (List.mem_cons_of_mem _ hq))

lemma nat_euler_head_tail_bound (S : Finset ℕ) (qs : List ℕ) (T : ℕ)
    (hT : 2 ≤ T)
    (hS2 : ∀ p ∈ S, 2 ≤ p)
    (h_head : ∀ p ∈ S, p < T → p ∈ qs)
    (hqs : ∀ q ∈ qs, 2 ≤ q ∧ q < T)
    (hcard : S.card ≤ qs.length) :
    (∏ p ∈ S, p) * prodPredList qs ≤ (∏ p ∈ S, (p - 1)) * prodList qs := by
  have h_pos_pred : ∀ n : ℕ, 2 ≤ n → (0 : ℚ) < (n : ℚ) - 1 := by
    intro n hn
    have h2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have h_ratio_ge : ∀ q : ℕ, 2 ≤ q → q < T →
      ((T : ℚ) / ((T : ℚ) - 1)) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
    intro q hq2 hqT
    rw [div_le_div_iff₀ (h_pos_pred T hT) (h_pos_pred q hq2)]
    have : (q : ℚ) ≤ (T : ℚ) := by exact_mod_cast (le_of_lt hqT)
    nlinarith
  have h_ratio_le : ∀ p : ℕ, T ≤ p →
      (p : ℚ) / ((p : ℚ) - 1) ≤ (T : ℚ) / ((T : ℚ) - 1) := by
    intro p hpT
    rw [div_le_div_iff₀ (h_pos_pred p (le_trans hT hpT)) (h_pos_pred T hT)]
    have : (T : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpT
    nlinarith
  have h_list_split : ∀ (l : List ℕ) (H : Finset ℕ),
      (∀ q ∈ l, 2 ≤ q ∧ q < T) → (∀ p ∈ H, p ∈ l) →
      (∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) * ((T : ℚ) / ((T : ℚ) - 1)) ^ (l.length - H.card) ≤
        (prodList l : ℚ) / (prodPredList l : ℚ) := by
    intro l
    induction l with
    | nil =>
      intro H _ hsub
      have hH : H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; exact absurd (hsub p hp) (by simp)
      subst hH
      simp [prodList, prodPredList]
    | cons a as ih =>
      intro H hl hsub
      have ha := hl a (List.mem_cons_self ..)
      have has : ∀ q ∈ as, 2 ≤ q ∧ q < T := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have h_pl_pos : (0 : ℚ) < (prodPredList as : ℚ) := by
        exact_mod_cast prodPredList_pos (fun q hq => (has q hq).1)
      have h_cons_eq : (prodList (a :: as) : ℚ) / (prodPredList (a :: as) : ℚ) =
          ((a : ℚ) / ((a : ℚ) - 1)) * ((prodList as : ℚ) / (prodPredList as : ℚ)) := by
        have h_sub : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        change (((a * prodList as : ℕ) : ℚ) / (((a - 1) * prodPredList as : ℕ) : ℚ)) = _
        push_cast
        rw [h_sub]
        field_simp [ne_of_gt h_pl_pos, ne_of_gt (h_pos_pred a ha.1)]
      rw [h_cons_eq]
      by_cases haH : a ∈ H
      · have hsub' : ∀ p ∈ H.erase a, p ∈ as := by
          intro p hp
          have hne := (Finset.mem_erase.mp hp).1
          have hmem := hsub p (Finset.mem_erase.mp hp).2
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact absurd rfl hne
          · exact h'
        have h_ih := ih (H.erase a) has hsub'
        have hcard_eq : (a :: as).length - H.card = as.length - (H.erase a).card := by
          have hc := Finset.card_erase_of_mem haH
          have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨a, haH⟩
          simp [hc]; omega
        rw [hcard_eq]
        have hprod_eq : ∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((a : ℚ) / ((a : ℚ) - 1)) * ∏ p ∈ H.erase a, ((p : ℚ) / ((p : ℚ) - 1)) :=
          (Finset.mul_prod_erase H _ haH).symm
        rw [hprod_eq, mul_assoc]
        apply mul_le_mul_of_nonneg_left h_ih
        exact div_nonneg (Nat.cast_nonneg a) (le_of_lt (h_pos_pred a ha.1))
      · have hsub' : ∀ p ∈ H, p ∈ as := by
          intro p hp
          rcases List.mem_cons.mp (hsub p hp) with rfl | h'
          · exact absurd hp haH
          · exact h'
        have h_ih := ih H has hsub'
        by_cases hle : H.card ≤ as.length
        · have hcard_eq : (a :: as).length - H.card = (as.length - H.card) + 1 := by
            simp; omega
          rw [hcard_eq, pow_succ]
          have hT_nn : (0 : ℚ) ≤ (T : ℚ) / ((T : ℚ) - 1) :=
            div_nonneg (Nat.cast_nonneg T) (le_of_lt (h_pos_pred T hT))
          have hH_nn : (0 : ℚ) ≤ ∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1)) := by
            apply Finset.prod_nonneg
            intro p hp
            exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos_pred p (has p (hsub' p hp)).1))
          calc (∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) *
                (((T : ℚ) / ((T : ℚ) - 1)) ^ (as.length - H.card) * ((T : ℚ) / ((T : ℚ) - 1)))
              = ((T : ℚ) / ((T : ℚ) - 1)) *
                ((∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) * ((T : ℚ) / ((T : ℚ) - 1)) ^ (as.length - H.card)) := by ring
            _ ≤ ((a : ℚ) / ((a : ℚ) - 1)) * ((prodList as : ℚ) / (prodPredList as : ℚ)) :=
                mul_le_mul (h_ratio_ge a ha.1 ha.2) h_ih
                  (mul_nonneg hH_nn (pow_nonneg hT_nn _))
                  (div_nonneg (Nat.cast_nonneg a) (le_of_lt (h_pos_pred a ha.1)))
        · have hcard_eq : (a :: as).length - H.card = 0 := by simp; omega
          have hcard_eq2 : as.length - H.card = 0 := by omega
          rw [hcard_eq]
          rw [hcard_eq2] at h_ih
          have h1_le : (1 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
            rw [le_div_iff₀ (h_pos_pred a ha.1)]; linarith
          have h_ih' : 0 ≤ (prodList as : ℚ) / (prodPredList as : ℚ) :=
            div_nonneg (Nat.cast_nonneg _) (le_of_lt h_pl_pos)
          calc (∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) * ((T : ℚ) / ((T : ℚ) - 1)) ^ 0
              ≤ (prodList as : ℚ) / (prodPredList as : ℚ) := h_ih
            _ = 1 * ((prodList as : ℚ) / (prodPredList as : ℚ)) := (one_mul _).symm
            _ ≤ ((a : ℚ) / ((a : ℚ) - 1)) * ((prodList as : ℚ) / (prodPredList as : ℚ)) :=
                mul_le_mul_of_nonneg_right h1_le h_ih'
  set head := S.filter (· < T)
  set tail := S.filter (fun p => ¬ p < T)
  have h_ht : head.card + tail.card = S.card :=
    Finset.card_filter_add_card_filter_not (· < T)
  have h_tail_le : tail.card ≤ qs.length - head.card := by omega
  have h_head_sub : ∀ p ∈ head, p ∈ qs := fun p hp =>
    h_head p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hT_ge1 : (1 : ℚ) ≤ (T : ℚ) / ((T : ℚ) - 1) := by
    rw [le_div_iff₀ (h_pos_pred T hT)]; linarith
  have h_tail_bound : ∏ p ∈ tail, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((T : ℚ) / ((T : ℚ) - 1)) ^ tail.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos_pred p (hS2 p (Finset.mem_filter.mp hp).1)))
    · intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      exact h_ratio_le p (by omega)
  have h_tail_pow : ((T : ℚ) / ((T : ℚ) - 1)) ^ tail.card ≤
      ((T : ℚ) / ((T : ℚ) - 1)) ^ (qs.length - head.card) :=
    pow_le_pow_right₀ hT_ge1 h_tail_le
  have h_head_nn : (0 : ℚ) ≤ ∏ p ∈ head, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos_pred p (hS2 p (Finset.mem_filter.mp hp).1)))
  have h_q_bound : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (prodList qs : ℚ) / (prodPredList qs : ℚ) := by
    calc ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
        = (∏ p ∈ head, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ tail, ((p : ℚ) / ((p : ℚ) - 1))) :=
          (Finset.prod_filter_mul_prod_filter_not S (· < T) _).symm
      _ ≤ (∏ p ∈ head, ((p : ℚ) / ((p : ℚ) - 1))) * ((T : ℚ) / ((T : ℚ) - 1)) ^ (qs.length - head.card) :=
          mul_le_mul_of_nonneg_left (le_trans h_tail_bound h_tail_pow) h_head_nn
      _ ≤ (prodList qs : ℚ) / (prodPredList qs : ℚ) := h_list_split qs head hqs h_head_sub
  have hS_pred_pos : (0 : ℚ) < ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    have : 0 < ∏ p ∈ S, (p - 1) := Finset.prod_pos fun p hp => by have := hS2 p hp; omega
    exact_mod_cast this
  have hqs_pred_pos : (0 : ℚ) < (prodPredList qs : ℚ) := by
    exact_mod_cast prodPredList_pos (fun q hq => (hqs q hq).1)
  have hS_div_eq : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((∏ p ∈ S, p : ℕ) : ℚ) / ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have := hS2 p hp
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hS_div_eq, div_le_div_iff₀ hS_pred_pos hqs_pred_pos] at h_q_bound
  rw [mul_comm ((prodList qs : ℚ))] at h_q_bound
  exact_mod_cast h_q_bound

lemma qpn_sigma_prefix_mod_last {N x : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT : T ⊆ N.primeFactors)
    (hx_mem : x ∈ N.primeFactors)
    (hdiff : N.primeFactors \ T = {x}) (hx1 : 1 < x) :
    prodSigma N T % x = 1 := by
  have hN : N ≠ 0 := h_qpn.1.ne'
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hx_dvd_N : x ∣ N := Nat.dvd_of_mem_primeFactors hx_mem
  have hsig_eq : sigma N = prodSigma N T * sigma (x ^ (N.factorization x)) := by
    have hs := sigma_split hN hT
    have hsing : prodSigma N {x} = sigma (x ^ (N.factorization x)) := by
      simp [prodSigma]
    rw [hdiff, hsing] at hs
    exact hs
  have hsig_x_mod : sigma (x ^ (N.factorization x)) % x = 1 := by
    rw [sigma_pp_eq_geom hx_prime, Finset.sum_range_succ']
    simp only [pow_zero]
    have hdvd : x ∣ ∑ k ∈ Finset.range (N.factorization x), x ^ (k + 1) := by
      apply Finset.dvd_sum
      intro k _
      exact ⟨x ^ k, by rw [pow_succ, mul_comm]⟩
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hx1
  have h2N1 : sigma N % x = 1 := by
    rw [h_qpn.2]
    obtain ⟨c, hc⟩ := hx_dvd_N
    rw [hc]
    have : 2 * (x * c) + 1 = 1 + x * (2 * c) := by ring
    rw [this, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hx1
  rw [hsig_eq, Nat.mul_mod, hsig_x_mod, mul_one, Nat.mod_mod] at h2N1
  exact h2N1

lemma quad_ratio_decreasing {x y : ℕ} (hxy : x ≤ y) :
    (y * y + y + 1) * (x * x) ≤ (x * x + x + 1) * (y * y) := by
  have h1 : x * x * y ≤ x * y * y := by
    have : x * y ≤ y * y := Nat.mul_le_mul_right y hxy
    calc x * x * y = x * (x * y) := by ring
      _ ≤ x * (y * y) := Nat.mul_le_mul_left x this
      _ = x * y * y := by ring
  have h2 : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
  linarith

lemma abundant_at_upper_bound {N lNum lDen pMin b p : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT : T ⊆ N.primeFactors)
    (hlo : lNum * prodPow N T ≤ lDen * prodSigma N T)
    (hpMin : pMin ≤ N) (hp_mem : p ∈ N.primeFactors) (hp_not : p ∉ T)
    (hpb : p ≤ b) (hab : isAbundantNat (lNum * (b * b + b + 1)) (lDen * (b * b)) pMin = true) :
    False := by
  obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
  have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_ge2 := qpn_factorization_ge_two h_qpn hp_mem
  have hT_sub : insert p T ⊆ N.primeFactors := Finset.insert_subset_iff.mpr ⟨hp_mem, hT⟩
  have hP : prodPow N (insert p T) = p ^ (N.factorization p) * prodPow N T := by
    rw [prodPow, Finset.prod_insert hp_not]; rfl
  have hS : prodSigma N (insert p T) = sigma (p ^ (N.factorization p)) * prodSigma N T := by
    rw [prodSigma, Finset.prod_insert hp_not]; rfl
  have hquad : (b * b + b + 1) * (p * p) ≤ (p * p + p + 1) * (b * b) :=
    quad_ratio_decreasing hpb
  have hmono : (p * p + p + 1) * p ^ (N.factorization p) ≤
      (p * p) * sigma (p ^ (N.factorization p)) := by
    have := sigma_pp_mono hp_prime hp_ge2
    rw [sigma_pp_eq_two hp_prime, sq] at this
    exact this
  have hstep : (b * b + b + 1) * p ^ (N.factorization p) ≤
      (b * b) * sigma (p ^ (N.factorization p)) := by
    have hpsq_pos : 0 < p * p := Nat.mul_pos hp_prime.pos hp_prime.pos
    have h1 : (b * b + b + 1) * p ^ (N.factorization p) * (p * p) ≤
        (b * b) * sigma (p ^ (N.factorization p)) * (p * p) := by
      calc (b * b + b + 1) * p ^ (N.factorization p) * (p * p)
          = ((b * b + b + 1) * (p * p)) * p ^ (N.factorization p) := by ring
        _ ≤ ((p * p + p + 1) * (b * b)) * p ^ (N.factorization p) := Nat.mul_le_mul_right _ hquad
        _ = (b * b) * ((p * p + p + 1) * p ^ (N.factorization p)) := by ring
        _ ≤ (b * b) * ((p * p) * sigma (p ^ (N.factorization p))) := Nat.mul_le_mul_left _ hmono
        _ = (b * b) * sigma (p ^ (N.factorization p)) * (p * p) := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpsq_pos
  have hlo' : (lNum * (b * b + b + 1)) * prodPow N (insert p T) ≤
      (lDen * (b * b)) * prodSigma N (insert p T) := by
    rw [hP, hS]
    calc lNum * (b * b + b + 1) * (p ^ (N.factorization p) * prodPow N T)
        = ((b * b + b + 1) * p ^ (N.factorization p)) * (lNum * prodPow N T) := by ring
      _ ≤ ((b * b) * sigma (p ^ (N.factorization p))) * (lDen * prodSigma N T) :=
          Nat.mul_le_mul hstep hlo
      _ = lDen * (b * b) * (sigma (p ^ (N.factorization p)) * prodSigma N T) := by ring
  exact qpn_abundant_contra h_qpn hT_sub hlo' hpMin hgt hgap

private lemma no_int_sq_between {s : ℕ} {y : ℤ}
    (hlo : (s : ℤ) * (s : ℤ) < y * y)
    (hhi : y * y < ((s : ℤ) + 1) * ((s : ℤ) + 1)) : False := by
  by_cases hy0 : 0 ≤ y
  · have h1 : (s : ℤ) < y := by nlinarith
    have h2 : y < (s : ℤ) + 1 := by nlinarith
    omega
  · have h1 : (s : ℤ) < -y := by nlinarith
    have h2 : -y < (s : ℤ) + 1 := by nlinarith
    omega

lemma allFixed_prod_eq {N : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodPow N (es.map Entry.p).toFinset = lDenOf es ∧
    prodSigma N (es.map Entry.p).toFinset = lNumOf es := by
  induction es with
  | nil => simp [prodPow, prodSigma, lDenOf, lNumOf]
  | cons x xs ih =>
    unfold allFixed at hfix
    simp only [Bool.and_eq_true] at hfix
    have hnodup := List.nodup_cons.mp hv.1
    have hxv := hv.2 x (List.mem_cons_self ..)
    have hxs : ValidEntries N xs :=
      ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨hPxs, hSxs⟩ := ih hxs hfix.2
    have hx_not : x.p ∉ (xs.map Entry.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hx_prime := Nat.prime_of_mem_primeFactors hxv.1
    have hx_eq : N.factorization x.p = x.e := hxv.2.2 hfix.1
    constructor
    · simp only [List.map_cons, List.toFinset_cons, prodPow, Finset.prod_insert hx_not, lDenOf,
        nat_mul_eq, nat_pow_eq]
      rw [hx_eq]
      exact congrArg (x.p ^ x.e * ·) hPxs
    · simp only [List.map_cons, List.toFinset_cons, prodSigma, Finset.prod_insert hx_not, lNumOf,
        nat_mul_eq]
      rw [hx_eq, sigmaPP_eq_sigma hx_prime]
      exact congrArg (sigma (x.p ^ x.e) * ·) hSxs

lemma checkLastPrimeWit_sound {allowOddSpecial : Bool}
    {N lNum lDen uNum uDen pMin x : ℕ} {es : List Entry} {w : LastPrimeWitness}
    (h_qpn : IsQuasiperfect N)
    (hOddSpecial : allowOddSpecial = true →
      Odd ((N.primeFactors.filter (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2)).card))
    (hv : ValidEntries N es)
    (hlo : lNum * prodPow N (es.map Entry.p).toFinset ≤ lDen * prodSigma N (es.map Entry.p).toFinset)
    (hhi : prodSigma N (es.map Entry.p).toFinset * uDen ≤ prodPow N (es.map Entry.p).toFinset * uNum)
    (huDen_pos : 0 < uDen)
    (hpMin : pMin ≤ N)
    (hx_mem : x ∈ N.primeFactors) (hx_not : x ∉ (es.map Entry.p).toFinset)
    (hdiff : N.primeFactors \ (es.map Entry.p).toFinset = {x})
    (hcheck : checkLastPrimeWit allowOddSpecial es lNum lDen uNum uDen pMin x w = true) :
    False := by
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hT_sub := validEntries_subset hv
  have hab_of_ge4 : 4 ≤ N.factorization x →
      isAbundantNat
        (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1))
        (lDen * (x * x * (x * x))) pMin = true → False := by
    intro hge4 hab
    obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
    have hT6_sub : insert x (es.map Entry.p).toFinset ⊆ N.primeFactors :=
      Finset.insert_subset_iff.mpr ⟨hx_mem, hT_sub⟩
    have hP6 : prodPow N (insert x (es.map Entry.p).toFinset) =
        x ^ (N.factorization x) * prodPow N (es.map Entry.p).toFinset := by
      rw [prodPow, Finset.prod_insert hx_not]; rfl
    have hS6 : prodSigma N (insert x (es.map Entry.p).toFinset) =
        sigma (x ^ (N.factorization x)) * prodSigma N (es.map Entry.p).toFinset := by
      rw [prodSigma, Finset.prod_insert hx_not]; rfl
    have hmono : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have := sigma_pp_mono hx_prime hge4
      rw [sigma_pp_eq_four hx_prime] at this
      have h1 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
      have h2 : x ^ 4 = x * x * (x * x) := by ring
      rw [h1, h2] at this
      exact this
    have hlo6 : (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1)) *
          prodPow N (insert x (es.map Entry.p).toFinset) ≤
        (lDen * (x * x * (x * x))) * prodSigma N (insert x (es.map Entry.p).toFinset) := by
      rw [hP6, hS6]
      calc lNum * (x * x * (x * x) + x * x * x + x * x + x + 1) *
            (x ^ (N.factorization x) * prodPow N (es.map Entry.p).toFinset)
          = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) *
            (lNum * prodPow N (es.map Entry.p).toFinset) := by ring
        _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) *
            (lDen * prodSigma N (es.map Entry.p).toFinset) := Nat.mul_le_mul hmono hlo
        _ = lDen * (x * x * (x * x)) *
            (sigma (x ^ (N.factorization x)) * prodSigma N (es.map Entry.p).toFinset) := by ring
    exact qpn_abundant_contra h_qpn hT6_sub hlo6 hpMin hgt hgap
  cases w with
  | comp d =>
    unfold checkLastPrimeWit at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcheck
    obtain ⟨⟨hd1, hdx⟩, hdvd⟩ := hcheck
    rcases hx_prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd) with rfl | rfl <;> omega
  | minExp =>
    unfold checkLastPrimeWit at hcheck
    simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨hmod, hab⟩ := hcheck
    have hge4 : 4 ≤ N.factorization x := by
      have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
      rcases hmod with (h83 | h85) | ⟨h3_guard, h31⟩
      · have := qpn_exp_mod8_3 h_qpn hx_mem h83; omega
      · have := qpn_exp_mod8_5 h_qpn hx_mem h85; omega
      · have h3 : 3 ∣ N := Nat.dvd_of_mem_primeFactors (hasPrime_sound hv h3_guard)
        exact qpn_exp_ge_four_of_mod h_qpn h3 hx_mem (Or.inr (Or.inr h31))
    exact hab_of_ge4 hge4 hab
  | split2 =>
    unfold checkLastPrimeWit at hcheck
    simp only [nat_add_eq, nat_mul_eq, Bool.and_eq_true, Nat.ble_eq] at hcheck
    obtain ⟨hdef, hab⟩ := hcheck
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
    have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
    by_cases hv2 : N.factorization x = 2
    · have htail : prodSigma N (N.primeFactors \ (es.map Entry.p).toFinset) * (x * x) ≤
          prodPow N (N.primeFactors \ (es.map Entry.p).toFinset) * (x * x + x + 1) := by
        rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton,
          hv2, sigma_pp_eq_two hx_prime, sq]
        linarith
      exact qpn_deficient_contra h_qpn hT_sub huDen_pos hhi
        (Nat.mul_pos hx_prime.pos hx_prime.pos) htail hdef
    · exact hab_of_ge4 (by omega) hab
  | modM =>
    unfold checkLastPrimeWit at hcheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_beq_false_iff] at hcheck
    obtain ⟨⟨hfix, hx1⟩, hne1⟩ := hcheck
    have hmod1 := qpn_sigma_prefix_mod_last h_qpn hT_sub hx_mem hdiff hx1
    rw [sigmaModList_sound hv hfix] at hmod1
    exact hne1 hmod1
  | disc s =>
    unfold checkLastPrimeWit at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hfix, hSlt2M⟩, h1leS⟩, hlo_sq⟩, hhi_sq⟩, hab⟩ := hcheck
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
    have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
    by_cases hv2 : N.factorization x = 2
    · obtain ⟨hPeq, hSeq⟩ := allFixed_prod_eq hv hfix
      have hN : N ≠ 0 := h_qpn.1.ne'
      have hN_eq : N = lDenOf es * (x * x) := by
        have hs := prodPow_split hN hT_sub
        rw [hdiff, hPeq, prodPow, Finset.prod_singleton, hv2, sq] at hs
        exact hs
      have hS_eq : sigma N = lNumOf es * (x * x + x + 1) := by
        have hs := sigma_split hN hT_sub
        rw [hdiff, hSeq, prodSigma, Finset.prod_singleton, hv2, sigma_pp_eq_two hx_prime] at hs
        exact hs
      have hqpn_eq : lNumOf es * (x * x + x + 1) = 2 * (lDenOf es * (x * x)) + 1 := by
        rw [← hS_eq, ← hN_eq]; exact h_qpn.2
      set M := lDenOf es
      set S := lNumOf es
      set d := S * S + 4 * ((2 * M - S) * (S - 1))
      set y : ℤ := 2 * (2 * (M : ℤ) - (S : ℤ)) * (x : ℤ) - (S : ℤ)
      have hy_sq : y * y = (d : ℤ) := by
        have hqpn_z : (S : ℤ) * ((x : ℤ) * (x : ℤ) + (x : ℤ) + 1) =
            2 * ((M : ℤ) * ((x : ℤ) * (x : ℤ))) + 1 := by exact_mod_cast hqpn_eq
        have hd_z : (d : ℤ) = (S : ℤ) * (S : ℤ) + 4 * ((2 * (M : ℤ) - (S : ℤ)) * ((S : ℤ) - 1)) := by
          dsimp only [d]
          zify [le_of_lt hSlt2M, h1leS]
        have halg : y * y - ((S : ℤ) * (S : ℤ) + 4 * ((2 * (M : ℤ) - (S : ℤ)) * ((S : ℤ) - 1))) =
            4 * (2 * (M : ℤ) - (S : ℤ)) *
              (2 * ((M : ℤ) * ((x : ℤ) * (x : ℤ))) + 1 - (S : ℤ) * ((x : ℤ) * (x : ℤ) + (x : ℤ) + 1)) := by
          dsimp only [y]; ring
        rw [hd_z]
        rw [hqpn_z] at halg
        linarith
      have hlo_z : (s : ℤ) * (s : ℤ) < y * y := by
        rw [hy_sq]; exact_mod_cast hlo_sq
      have hhi_z : y * y < ((s : ℤ) + 1) * ((s : ℤ) + 1) := by
        rw [hy_sq]; exact_mod_cast hhi_sq
      exact no_int_sq_between hlo_z hhi_z
    · exact hab_of_ge4 (by omega) hab
  | oddSpecial =>
    unfold checkLastPrimeWit at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨⟨⟨hallow, hfix4⟩, hx4⟩, heven⟩ := hcheck
    have hcount := specialFactorCount_sound hv hfix4
    have h_union : N.primeFactors = insert x (es.map Entry.p).toFinset := by
      ext q
      constructor
      · intro hq
        by_cases hm : q ∈ (es.map Entry.p).toFinset
        · exact Finset.mem_insert_of_mem hm
        · have hqin : q ∈ N.primeFactors \ (es.map Entry.p).toFinset := Finset.mem_sdiff.mpr ⟨hq, hm⟩
          rw [hdiff, Finset.mem_singleton] at hqin
          rw [hqin]
          exact Finset.mem_insert_self x _
      · intro hq
        rcases Finset.mem_insert.mp hq with rfl | hm
        · exact hx_mem
        · exact hT_sub hm
    have hspec_eq :
        N.primeFactors.filter (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2) =
        (es.map Entry.p).toFinset.filter (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2) := by
      rw [h_union, Finset.filter_insert]
      have hx_not1 : ¬ (x % 4 = 1 ∧ N.factorization x % 4 = 2) := by omega
      simp [hx_not1]
    have hodd := hOddSpecial hallow
    rw [hspec_eq, hcount] at hodd
    rcases hodd with ⟨k, hk⟩
    omega

lemma checkLastPrimeRange_sound {allowOddSpecial : Bool}
    {N lNum lDen uNum uDen pMin pLast : ℕ} {es : List Entry}
    {wits : List (Nat × LastPrimeWitness)}
    (h_qpn : IsQuasiperfect N)
    (hOddSpecial : allowOddSpecial = true →
      Odd ((N.primeFactors.filter (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2)).card))
    (hv : ValidEntries N es)
    (hlo : lNum * prodPow N (es.map Entry.p).toFinset ≤ lDen * prodSigma N (es.map Entry.p).toFinset)
    (hhi : prodSigma N (es.map Entry.p).toFinset * uDen ≤ prodPow N (es.map Entry.p).toFinset * uNum)
    (huDen_pos : 0 < uDen)
    (hpMin : pMin ≤ N)
    (hpLast_mem : pLast ∈ N.primeFactors) (hpLast_not : pLast ∉ (es.map Entry.p).toFinset)
    (hdiff : N.primeFactors \ (es.map Entry.p).toFinset = {pLast}) :
    ∀ steps start, start ≤ pLast → pLast < start + steps →
      checkLastPrimeRange allowOddSpecial es lNum lDen uNum uDen pMin wits steps start = true →
      False := by
  intro steps
  induction steps with
  | zero => intro start h1 h2 _; omega
  | succ steps ih =>
    intro start h1 h2 hcheck
    unfold checkLastPrimeRange at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    by_cases heq : pLast = start
    · subst heq
      have hpLast_prime := Nat.prime_of_mem_primeFactors hpLast_mem
      have hsc : isSmallComp pLast = false := by
        cases h : isSmallComp pLast
        · rfl
        · exact absurd hpLast_prime (not_prime_of_isSmallComp h)
      have hc : isComposite pLast = false := by
        cases h : isComposite pLast
        · rfl
        · exact absurd hpLast_prime (not_prime_of_isComposite h)
      simp only [hsc, hc, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases hlu : lookupLastPrimeWit pLast wits with
      | none => rw [hlu] at hcheck; simp at hcheck
      | some w =>
        rw [hlu] at hcheck
        simp only at hcheck
        cases hcw : checkLastPrimeWit allowOddSpecial es lNum lDen uNum uDen pMin pLast w with
        | false => simp [hcw] at hcheck
        | true =>
          exact checkLastPrimeWit_sound h_qpn hOddSpecial hv hlo hhi huDen_pos hpMin
            hpLast_mem hpLast_not hdiff hcw
    · split_ifs at hcheck
      all_goals exact ih (start + 1) (by omega) (by omega) hcheck

lemma applyMultilinearLifts_valid {mode : RemMode} {N : ℕ}
    (h_qpn : IsQuasiperfect N)
    (lifts : List (Nat × Nat × List (Nat × ExpWitness))) :
    ∀ {st : PartitionState} {es' : List Entry},
      applyMultilinearLifts lifts st.entries = some es' →
      ValidState mode N st →
      ValidState mode N { st with entries := es' } := by
  induction lifts with
  | nil =>
    intro st es' h hs
    simp only [applyMultilinearLifts, Option.some.injEq] at h
    subst h
    exact hs
  | cons hd tl ih =>
    intro st es' h hs
    rcases hd with ⟨idx, eNext, wits⟩
    unfold applyMultilinearLifts at h
    simp only [cond_eq_ite, nat_sub_eq, nat_div_eq, nat_mod_eq] at h
    cases hget : st.entries[idx]? with
    | none => rw [hget] at h; cases h
    | some x =>
      rw [hget] at h
      simp only at h
      split_ifs at h with hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcond
      obtain ⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩ := hcond
      have hx_mem : x ∈ st.entries := List.mem_of_getElem? hget
      have hx_v := hs.entries_valid.2 x hx_mem
      have hv_even := qpn_factorization_even h_qpn x.p
      have hge_next : eNext ≤ N.factorization x.p := by
        by_contra hlt_e
        have hlo_e : x.e ≤ N.factorization x.p := hx_v.2.1
        have hhi_e : N.factorization x.p < x.e + 2 * ((eNext - x.e) / 2) := by omega
        exact checkEvenRange_sound h_qpn hs.entries_valid hx_v.1
          ((eNext - x.e) / 2) x.e (Nat.dvd_of_mod_eq_zero he2) hrange
          (N.factorization x.p) hlo_e hhi_e hv_even rfl
      have hs' := updateEntry_validState (f' := false) hs hget hge_next (fun h' => by cases h')
      exact ih (st := { st with entries := updateEntry idx eNext false st.entries }) h hs'

end UALBF.QPN.ReflectiveCert
