import UALBF.QPN.Div3Omega8Core
import UALBF.QPN.HagisCohen
import UALBF.QPN.TouchardQPN
import UALBF.QPN.PrasadSunitha
import UALBF.QPN.SmoothnessBound
import UALBF.QPN.AbundancyBound

/-!
# Soundness Proof for the Pure-Kernel 7-Prime Reflective Verifier (`3 ∣ N ∧ ω(N) = 7`)

Proves soundness of the pure-kernel `Nat`/`Bool` sharded 7-prime partition checker
defined in `UALBF.QPN.Div3Omega8Core`:
```lean
theorem checkDiv3Omega8_sound (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert)
    (hcheck : checkDiv3Omega8 root specs shards = true) :
    ∀ N, IsQuasiperfect N → 3 ∣ N → N.primeFactors.card ≠ 7
```

Every rule is backed strictly by existing proven Lean 4 theorems:
- Root valuation (`3^4 ∣ N`): `UALBF.QPN.Valuation.val_3_ge_4`
- Automatic prime valuation lower bounds: `UALBF.QPN.Valuation.val_ge_6_of_mod8_5`,
  `UALBF.QPN.Valuation.qpn_exp_ge_four_of_mod`, `UALBF.QPN.BasicProperties.qpn_factorization_ge_two`
- Cattaneo mod-8 exponent & prime obstructions: `qpn_exp_mod8_1`, `qpn_exp_mod8_3`,
  `qpn_exp_mod8_5`, `qpn_exp_ne_of_cattaneo`
- Hagis–Cohen mod-3 rule: `qpn_exp_mod3_rule`, `rust_sieve_soundness_mod_3`
- Touchard mod-24 obstruction: `UALBF.QPN.TouchardQPN.qpn_sigma_mod_24`
- Odd special factors obstruction: `UALBF.QPN.PrasadSunitha.qpn_odd_special_factors`
- Coprimality (`gcd(N, σ(N)) = 1`): `qpn_exp_ne_of_coprime`
- Abundancy overflow & starvation: `qpn_abundant_contra`, `qpn_deficient_contra`

Zero `sorry`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.Div3Omega8

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.TouchardQPN
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.HagisCohen
open UALBF.QPN.SmoothnessBound
open UALBF.QPN.AbundancyBound
open UALBF.Engine.SieveSoundness

/-! ### Part 1: Primitive Normalization & Equality Helpers -/

private lemma cond_eq_ite {α : Type} (b : Bool) (t e : α) :
    cond b t e = if b = true then t else e := by
  cases b <;> rfl

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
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

/-! ### Part 3: Arithmetic Helpers, ValidEntries, and ValidState -/

lemma sigmaPP_eq_sigma {p e : ℕ} (hp : p.Prime) : sigmaPP p e = sigma (p ^ e) := by
  unfold sigmaPP
  exact (sigma_pp_div hp).symm

def ValidEntries (N : ℕ) (es : List Entry) : Prop :=
  (es.map Entry.p).Nodup ∧
  ∀ x ∈ es, x.p ∈ N.primeFactors ∧ x.e ≤ N.factorization x.p ∧
    (x.fixed = true → N.factorization x.p = x.e)

structure ValidState (N : ℕ) (st : PartitionState) : Prop where
  entries_valid : ValidEntries N st.entries
  entries_le_last : ∀ x ∈ st.entries, x.p ≤ st.lastP
  all_covered : ∀ p ∈ N.primeFactors, p ∈ (st.entries.map Entry.p).toFinset ∨ st.lastP < p
  rem_eq : (N.primeFactors \ (st.entries.map Entry.p).toFinset).card = st.rem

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

lemma validState_tail_gt {N : ℕ} {st : PartitionState}
    (hs : ValidState N st) {p : ℕ}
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

lemma add_prime_valid {N p eInit : ℕ} {st : PartitionState}
    (hs : ValidState N st)
    (hp_mem : p ∈ N.primeFactors) (hp_gt : st.lastP < p)
    (hp_min : ∀ q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset, p ≤ q)
    (he_le : eInit ≤ N.factorization p) :
    ValidState N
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
    rw [Finset.card_erase_of_mem hp_in_diff, hs.rem_eq]

/-! ### Part 4: Valuation, Modular, Touchard, and Odd Special Factor Soundness -/

lemma minExpForDiv3_sound {N p : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hp : p ∈ N.primeFactors) :
    2 ∣ minExpForDiv3 p ∧ minExpForDiv3 p ≤ N.factorization p := by
  unfold minExpForDiv3
  simp only [cond_eq_ite, nat_mod_eq, Bool.or_eq_true, Nat.beq_eq]
  split_ifs with h5 h31
  · exact ⟨⟨3, rfl⟩, val_ge_6_of_mod8_5 h_qpn hp h5⟩
  · exact ⟨⟨2, rfl⟩, qpn_exp_ge_four_of_mod h_qpn h3 hp (by rcases h31 with h | h <;> tauto)⟩
  · exact ⟨⟨1, rfl⟩, qpn_factorization_ge_two h_qpn hp⟩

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
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hv : ValidEntries N es)
    (hp : p ∈ N.primeFactors) (hk_even : 2 ∣ k)
    (hcheck : checkExpWit es p k w = true) :
    N.factorization p ≠ k := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  cases w with
  | mod8 =>
    exact checkMod8Invalid_sound h_qpn hp hcheck
  | mod3 =>
    intro heq
    unfold checkExpWit at hcheck
    simp only [nat_add_eq, nat_mod_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hcheck
    rcases hcheck with ⟨hp3, hk3⟩ | hsig3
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
    have hq_prime := prime_of_isPrimeBool hq_p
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
  | cyclotomic r q =>
    intro heq
    unfold checkExpWit at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Nat.beq_eq] at hcheck
    obtain ⟨⟨⟨⟨hr_p, _hr_ne2⟩, hr_dvd_k1⟩, hq_dvd_sig⟩, hq_cond⟩ := hcheck
    have hr_prime := prime_of_isPrimeBool hr_p
    have hr_ge1 : 1 ≤ r := hr_prime.one_lt.le
    have hr_dvd : r ∣ k + 1 := Nat.dvd_of_mod_eq_zero hr_dvd_k1
    have hsig_dvd_k : sigma (p ^ (r - 1)) ∣ sigma (p ^ k) := by
      have h := sigma_pp_dvd_sigma_pp_of_dvd hprime hr_ge1 (Nat.succ_pos k) hr_dvd
      simpa using h
    have hq_dvd_r : q ∣ sigma (p ^ (r - 1)) := by
      rw [← sigmaPP_eq_sigma hprime]
      exact Nat.dvd_of_mod_eq_zero hq_dvd_sig
    have hq_dvd_k : q ∣ sigma (p ^ k) := dvd_trans hq_dvd_r hsig_dvd_k
    obtain ⟨j, hj⟩ := hk_even
    have hexact : ExactValuation p (2 * j) N := by
      rw [← hj, ← heq]; exact qpn_exact_val h_qpn hp
    have hsig_dvd_N : sigma (p ^ k) ∣ sigma N := by
      rw [hj]; exact exact_val_sigma_dvd hprime hexact
    have hq_dvd_sigN : q ∣ sigma N := dvd_trans hq_dvd_k hsig_dvd_N
    rcases hq_cond with ⟨⟨hq_p, _hq_ne2⟩, hq_mod⟩ | hhasq
    · have hq_prime := prime_of_isPrimeBool hq_p
      have hsigN_ne0 : sigma N ≠ 0 := by
        have := h_qpn.2; omega
      have hq_mem : q ∈ (sigma N).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_sigN, hsigN_ne0⟩
      have hgood := qpn_sigma_prime_factor_mod_8 h_qpn hq_mem
      omega
    · have hq_mem := hasPrime_sound hv hhasq
      exact qpn_dvd_sigma_not_dvd h_qpn (Nat.prime_of_mem_primeFactors hq_mem)
        hq_dvd_sigN (Nat.dvd_of_mem_primeFactors hq_mem)

lemma checkEvenRange_sound {N p : ℕ} {es : List Entry} {wits : List (Nat × ExpWitness)}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hv : ValidEntries N es)
    (hp : p ∈ N.primeFactors) :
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
          exact checkExpWit_sound h_qpn h3 hv hp h2s hcw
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

private def fixedPrimeSet (es : List Entry) : Finset ℕ :=
  ((es.filter (fun x => x.fixed)).map Entry.p).toFinset

private lemma fixedPrimeSet_subset {N : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    fixedPrimeSet es ⊆ N.primeFactors := by
  intro p hp
  unfold fixedPrimeSet at hp
  rw [List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨x, hx, rfl⟩
  rw [List.mem_filter] at hx
  exact (hv.2 x hx.1).1

private lemma fixedSigmaMod_sound {N m : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    prodSigma N (fixedPrimeSet es) % m = fixedSigmaMod m es := by
  induction es with
  | nil => simp [fixedPrimeSet, prodSigma, fixedSigmaMod, nat_mod_eq]
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have ha := hv.2 a (List.mem_cons_self ..)
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not_mem : a.p ∉ fixedPrimeSet as := by
      intro hm
      unfold fixedPrimeSet at hm
      rw [List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨y, hy, hyp⟩
      rw [List.mem_filter] at hy
      exact hnodup.1 (List.mem_map.mpr ⟨y, hy.1, hyp⟩)
    unfold fixedSigmaMod
    cases hf : a.fixed
    · have hset : fixedPrimeSet (a :: as) = fixedPrimeSet as := by
        simp [fixedPrimeSet, hf]
      rw [hset]
      exact ih has
    · have hset : fixedPrimeSet (a :: as) = insert a.p (fixedPrimeSet as) := by
        simp [fixedPrimeSet, hf, List.toFinset_cons]
      have hS_eq : prodSigma N (fixedPrimeSet (a :: as)) =
          sigma (a.p ^ (N.factorization a.p)) * prodSigma N (fixedPrimeSet as) := by
        rw [hset, prodSigma, Finset.prod_insert ha_not_mem]; rfl
      rw [hS_eq, Nat.mul_mod, ih has, ha.2.2 hf,
        ← sigmaPP_eq_sigma (Nat.prime_of_mem_primeFactors ha.1)]
      rfl

lemma checkTouchardResidues_sound {s : ℕ} :
    ∀ n, checkTouchardResidues s n = true →
      ∀ r < n, (s * r) % 24 ≠ 3 ∧ (s * r) % 24 ≠ 19 := by
  intro n
  induction n with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    unfold checkTouchardResidues at h
    simp only [nat_mul_eq, nat_mod_eq, Bool.and_eq_true, Bool.not_eq_true',
      nat_beq_false_iff] at h
    rcases h with ⟨⟨h3, h19⟩, hrest⟩
    by_cases heq : r = n
    · subst heq; exact ⟨h3, h19⟩
    · exact ih hrest r (by omega)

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

/-! ### Part 5: Abundancy, Euler Tail, and Last-Prime Range Helpers -/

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

lemma nat_uniform_tail_bound (S : Finset ℕ) (m : ℕ)
    (hm : 1 ≤ m) (hS : ∀ p ∈ S, m + 1 ≤ p) :
    (∏ p ∈ S, p) * m ^ S.card ≤ (∏ p ∈ S, (p - 1)) * (m + 1) ^ S.card := by
  have h_prod : ∏ p ∈ S, (p * m) ≤ ∏ p ∈ S, ((p - 1) * (m + 1)) := by
    apply Finset.prod_le_prod'
    intro p hp
    have hge := hS p hp
    zify [show 1 ≤ p by omega]
    nlinarith
  simpa [Finset.prod_mul_distrib, Finset.prod_const] using h_prod

lemma eNumOf_eDenOf_eq {N : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    eNumOf es = ∏ p ∈ (es.map Entry.p).toFinset, p ∧
    eDenOf es = ∏ p ∈ (es.map Entry.p).toFinset, (p - 1) := by
  induction es with
  | nil => simp [eNumOf, eDenOf]
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not : a.p ∉ (as.map Entry.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map Entry.p).toFinset = insert a.p (as.map Entry.p).toFinset := by
      simp [List.toFinset_cons]
    obtain ⟨ihN, ihD⟩ := ih has
    constructor
    · rw [hset, Finset.prod_insert ha_not, ← ihN]; rfl
    · rw [hset, Finset.prod_insert ha_not, ← ihD]; rfl

lemma hasEntryGe_sound {N p eMin : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (h : hasEntryGe p eMin es = true) :
    p ∈ N.primeFactors ∧ p ∈ (es.map Entry.p).toFinset ∧ eMin ≤ N.factorization p := by
  induction es with
  | nil => simp [hasEntryGe] at h
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have ha := hv.2 a (List.mem_cons_self ..)
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    unfold hasEntryGe at h
    simp only [cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    split_ifs at h with hc
    · rcases hc with ⟨rfl, hle⟩
      exact ⟨ha.1, by simp [List.toFinset_cons], le_trans hle ha.2.1⟩
    · obtain ⟨h1, h2, h3⟩ := ih has h
      exact ⟨h1, by simp [List.toFinset_cons, h2], h3⟩

/-- Tightened `3 ∣ N` Euler ceiling refutation backed by `qpn_totient_bound_div_3`
    (which uses `correction_factor_bound_div_3` to establish `N / φ(N) < 20522 / 10000`). -/
lemma isEulerCeilingExceeded_contra {N : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hT : T ⊆ N.primeFactors)
    (hcheck : isEulerCeilingExceeded (∏ p ∈ T, p) (∏ p ∈ T, (p - 1)) = true) :
    False := by
  unfold isEulerCeilingExceeded at hcheck
  simp only [nat_mul_eq, Nat.ble_eq] at hcheck
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have htot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have htot := Nat.totient_eq_mul_prod_factors N
    have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
    have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
    have h_prod_pos : (0 : ℚ) < ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) := by
      apply Finset.prod_pos
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpinv : (p : ℚ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, one_div_le_one_div (by linarith) (by norm_num)]; linarith
      linarith
    have h_inv_eq : (N : ℚ) / (N.totient : ℚ) =
        (∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹))⁻¹ := by
      rw [htot]
      field_simp [ne_of_gt hN_pos, ne_of_gt h_prod_pos]
    rw [h_inv_eq, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  have hsub_le : ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← Finset.prod_sdiff hT]
    have h1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors \ T, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.one_le_prod
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
      rw [one_le_div (by linarith)]; linarith
    have h2 : (0 : ℚ) ≤ ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (hT hp)).two_le
      exact div_nonneg (by linarith) (by linarith)
    nlinarith
  have hT_div : ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((∏ p ∈ T, p : ℕ) : ℚ) / ((∏ p ∈ T, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (hT hp)).two_le
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden_pos : (0 : ℚ) < ((∏ p ∈ T, (p - 1) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => by have := (Nat.prime_of_mem_primeFactors (hT hp)).two_le; omega)
  have hcheck_q : (UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
      (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) ≤
      ((∏ p ∈ T, p : ℕ) : ℚ) / ((∏ p ∈ T, (p - 1) : ℕ) : ℚ) := by
    have hden_c : (0 : ℚ) < (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) := by
      norm_num [UALBF.Manifest.EULER_CEILING_DIV_3_DEN]
    rw [div_le_div_iff₀ hden_c hden_pos]
    have hq : ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM * ∏ p ∈ T, (p - 1) : ℕ) : ℚ) ≤
        ((UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ∏ p ∈ T, p : ℕ) : ℚ) :=
      Nat.cast_le.mpr hcheck
    rw [Nat.cast_mul, Nat.cast_mul] at hq
    linarith
  have hbound := qpn_totient_bound_div_3 h_qpn h3
  rw [htot_eq] at hbound
  rw [← hT_div] at hcheck_q
  linarith

private lemma sigma_pp_eq_six {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 6) = p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  rw [sigma_pp_eq_geom hp]
  simp [Finset.sum_range_succ]
  ring

lemma checkHiLoop_sound {N l5n l5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hpMin : pMin ≤ N)
    (hgt : ∀ q ∈ N.primeFactors \ T5, x < q) :
    ∀ steps hi,
      (∀ q ∈ N.primeFactors \ T5, q ≤ hi) →
      checkHiLoop l5n l5d pMin x hi steps = true →
      N.primeFactors \ T5 = ∅ := by
  intro steps
  induction steps with
  | zero => intro hi _ h; simp [checkHiLoop] at h
  | succ steps ih =>
    intro hi hle hcheck
    unfold checkHiLoop at hcheck
    simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
    by_cases hhi_le : hi ≤ x
    · ext q
      simp only [Finset.notMem_empty, iff_false]
      intro hq
      have := hgt q hq
      have := hle q hq
      omega
    · have hble : Nat.ble hi x = false := by
        rw [Bool.eq_false_iff]; simp [Nat.ble_eq]; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases hab : isAbundantNat (l5n * (hi * hi + hi + 1)) (l5d * (hi * hi)) pMin = true
      · by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact abundant_at_upper_bound h_qpn hT5 hlo5 hpMin
          (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2 (hle q hq) hab
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases hsc : isSmallComp hi = true
        · simp only [hsc, ↓reduceIte] at hcheck
          have hnotp := not_prime_of_isSmallComp hsc
          have hle' : ∀ q ∈ N.primeFactors \ T5, q ≤ hi - 1 := by
            intro q hq
            have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
            have hqle := hle q hq
            have hqne : q ≠ hi := fun heq => hnotp (heq ▸ hqp)
            omega
          exact ih (hi - 1) hle' hcheck
        · simp [hsc] at hcheck

lemma checkRangeLU_sound {N l5n l5d u5n u5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hhi5 : prodSigma N T5 * u5d ≤ prodPow N T5 * u5n)
    (hu5d_pos : 0 < u5d) (hpMin : pMin ≤ N)
    (hcard : (N.primeFactors \ T5).card ≤ 1)
    (hgt : ∀ q ∈ N.primeFactors \ T5, x < q)
    (hcheck : checkRangeLU l5n l5d u5n u5d pMin x = true) :
    False := by
  unfold checkRangeLU at hcheck
  simp only [cond_eq_ite, nat_sub_eq, nat_mul_eq, nat_div_eq] at hcheck
  by_cases hab : isAbundantNat l5n l5d pMin = true
  · obtain ⟨h1, h2⟩ := isAbundantNat_sound hab
    exact qpn_abundant_contra h_qpn hT5 hlo5 hpMin h1 h2
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hle : 2 * u5d ≤ u5n
    · have hble : Nat.ble (2 * u5d) u5n = true := Nat.ble_eq.mpr hle
      simp [hble] at hcheck
    · have hble : Nat.ble (2 * u5d) u5n = false := by
        rw [Bool.eq_false_iff]; simp [Nat.ble_eq]; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hcheck
      set hi := (2 * u5d - 1) / (2 * u5d - u5n)
      have hle_hi : ∀ q ∈ N.primeFactors \ T5, q ≤ hi := by
        intro q hq
        by_contra hgt_hi
        have hq_mem : q ∈ N.primeFactors := (Finset.mem_sdiff.mp hq).1
        have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
        have hdiff : N.primeFactors \ T5 = {q} := by
          have hc1 : (N.primeFactors \ T5).card = 1 := by
            have := Finset.card_pos.mpr ⟨q, hq⟩; omega
          obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc1
          rw [hr] at hq ⊢
          have : q = r := Finset.mem_singleton.mp hq
          subst this; rfl
        have htail : prodSigma N (N.primeFactors \ T5) * (q - 1) ≤
            prodPow N (N.primeFactors \ T5) * q := by
          rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
          exact le_of_lt (sigma_pp_lt_euler hq_prime)
        have hq_ge : hi + 1 ≤ q := by omega
        have hd_pos : 0 < 2 * u5d - u5n := by omega
        have hdiv : 2 * u5d ≤ (hi + 1) * (2 * u5d - u5n) := by
          have h1 : (2 * u5d - u5n) * hi + (2 * u5d - 1) % (2 * u5d - u5n) = 2 * u5d - 1 :=
            Nat.div_add_mod (2 * u5d - 1) (2 * u5d - u5n)
          have h2 := Nat.mod_lt (2 * u5d - 1) hd_pos
          have h3 : (hi + 1) * (2 * u5d - u5n) = (2 * u5d - u5n) * hi + (2 * u5d - u5n) := by ring
          omega
        have hmul : 2 * u5d ≤ q * (2 * u5d - u5n) :=
          le_trans hdiv (Nat.mul_le_mul_right _ hq_ge)
        have hbound : u5n * q ≤ 2 * u5d * (q - 1) := by
          have hq1 : 1 ≤ q := by have := hq_prime.two_le; omega
          zify [hq1, show u5n ≤ 2 * u5d by omega] at hmul ⊢
          nlinarith
        exact qpn_deficient_contra h_qpn hT5 hu5d_pos hhi5
          (by have := hq_prime.two_le; omega) htail hbound
      have hemp := checkHiLoop_sound h_qpn hT5 hlo5 hpMin hgt 12 hi hle_hi hcheck
      have htail : prodSigma N (N.primeFactors \ T5) * 1 ≤
          prodPow N (N.primeFactors \ T5) * 1 := by
        rw [hemp]; simp [prodSigma, prodPow]
      exact qpn_deficient_contra h_qpn hT5 hu5d_pos hhi5 Nat.one_pos htail (by omega)

lemma isSmallCompWheel_sound {n : ℕ} (h : isSmallCompWheel n = true) : ¬ n.Prime := by
  unfold isSmallCompWheel at h
  simp only [cond_eq_ite, nat_mod_eq, Nat.ble_eq, Nat.beq_eq] at h
  by_cases h23 : n ≤ 23
  · simp [h23] at h
  · simp only [h23, ↓reduceIte] at h
    intro hp
    split_ifs at h with h7 h11 h13 h17 h19
    · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h7) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h11) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero h13) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 17 (Nat.dvd_of_mod_eq_zero h17) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 19 (Nat.dvd_of_mod_eq_zero h19) with h' | h' <;> omega
    · rcases hp.eq_one_or_self_of_dvd 23 (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) with h' | h' <;> omega

lemma checkTwoPrimeFast_sound {useEuler : Bool} {N ln ld un ud pMin x : ℕ} {T4 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (hx_mem : x ∈ N.primeFactors) (hx_not : x ∉ T4)
    (hcard : (N.primeFactors \ insert x T4).card ≤ 1)
    (hgt : ∀ q ∈ N.primeFactors \ insert x T4, x < q)
    (hcheck : checkTwoPrimeFast useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1)) ln ld un ud pMin x = true) :
    False := by
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hx_ge2 := qpn_factorization_ge_two h_qpn hx_mem
  have hx_even := qpn_factorization_even h_qpn x
  have hT5 : insert x T4 ⊆ N.primeFactors := Finset.insert_subset_iff.mpr ⟨hx_mem, hT4⟩
  have hP5 : prodPow N (insert x T4) = x ^ (N.factorization x) * prodPow N T4 := by
    rw [prodPow, Finset.prod_insert hx_not]; rfl
  have hS5 : prodSigma N (insert x T4) = sigma (x ^ (N.factorization x)) * prodSigma N T4 := by
    rw [prodSigma, Finset.prod_insert hx_not]; rfl
  have hhi_eul : prodSigma N (insert x T4) * (ud * (x - 1)) ≤
      prodPow N (insert x T4) * (un * x) := by
    rw [hP5, hS5]
    have heul := le_of_lt (sigma_pp_lt_euler (e := N.factorization x) hx_prime)
    calc sigma (x ^ (N.factorization x)) * prodSigma N T4 * (ud * (x - 1))
        = (sigma (x ^ (N.factorization x)) * (x - 1)) * (prodSigma N T4 * ud) := by ring
      _ ≤ (x ^ (N.factorization x) * x) * (prodPow N T4 * un) := Nat.mul_le_mul heul hhi4
      _ = x ^ (N.factorization x) * prodPow N T4 * (un * x) := by ring
  have hudx_pos : 0 < ud * (x - 1) := Nat.mul_pos hud_pos (by have := hx_prime.two_le; omega)
  have hsc : isSmallCompWheel x = false := by
    cases h : isSmallCompWheel x
    · rfl
    · exact absurd hx_prime (isSmallCompWheel_sound h)
  have hc : isComposite x = false := by
    cases h : isComposite x
    · rfl
    · exact absurd hx_prime (not_prime_of_isComposite h)
  have heul_false : isEulerCeilingExceeded ((∏ p ∈ T4, p) * x) ((∏ p ∈ T4, (p - 1)) * (x - 1)) = false := by
    cases h : isEulerCeilingExceeded ((∏ p ∈ T4, p) * x) ((∏ p ∈ T4, (p - 1)) * (x - 1))
    · rfl
    · exfalso
      have hN_ins : ∏ p ∈ insert x T4, p = (∏ p ∈ T4, p) * x := by
        rw [Finset.prod_insert hx_not, mul_comm]
      have hD_ins : ∏ p ∈ insert x T4, (p - 1) = (∏ p ∈ T4, (p - 1)) * (x - 1) := by
        rw [Finset.prod_insert hx_not, mul_comm]
      rw [← hN_ins, ← hD_ins] at h
      exact isEulerCeilingExceeded_contra h_qpn h3 hT5 h
  have hmono2 : (x * x + x + 1) * x ^ (N.factorization x) ≤
      (x * x) * sigma (x ^ (N.factorization x)) := by
    have h := sigma_pp_mono hx_prime hx_ge2
    rw [sigma_pp_eq_two hx_prime, sq] at h; exact h
  have hlo2 : (ln * (x * x + x + 1)) * prodPow N (insert x T4) ≤
      (ld * (x * x)) * prodSigma N (insert x T4) := by
    rw [hP5, hS5]
    calc ln * (x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
        = ((x * x + x + 1) * x ^ (N.factorization x)) * (ln * prodPow N T4) := by ring
      _ ≤ ((x * x) * sigma (x ^ (N.factorization x))) * (ld * prodSigma N T4) :=
          Nat.mul_le_mul hmono2 hlo4
      _ = ld * (x * x) * (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
  unfold checkTwoPrimeFast at hcheck
  simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_mod_eq,
    hsc, hc, heul_false, ite_self, Bool.false_eq_true, ↓reduceIte] at hcheck
  split_ifs at hcheck with hfast hm5 hrl6 hm31 hrl4 h2
  · exact checkRangeLU_sound h_qpn hT5 hlo2 hhi_eul hudx_pos hpMin hcard hgt hfast
  · have hm5' : x % 8 = 5 := by simpa [Nat.beq_eq] using hm5
    have hge6 : 6 ≤ N.factorization x := val_ge_6_of_mod8_5 h_qpn hx_mem hm5'
    have hmono6 : (x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
          x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x) * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have h := sigma_pp_mono hx_prime hge6
      rw [sigma_pp_eq_six hx_prime] at h
      have h1 : x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 =
          x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
          x * x * x + x * x + x + 1 := by ring
      have h2 : x ^ 6 = x * x * (x * x) * (x * x) := by ring
      rw [h1, h2] at h; exact h
    have hlo6 : (ln * (x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
          x * x * x + x * x + x + 1)) * prodPow N (insert x T4) ≤
        (ld * (x * x * (x * x) * (x * x))) * prodSigma N (insert x T4) := by
      rw [hP5, hS5]
      calc ln * (x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
              x * x * x + x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
          = ((x * x * (x * x) * (x * x) + x * x * (x * x) * x + x * x * (x * x) +
              x * x * x + x * x + x + 1) * x ^ (N.factorization x)) * (ln * prodPow N T4) := by ring
        _ ≤ ((x * x * (x * x) * (x * x)) * sigma (x ^ (N.factorization x))) *
              (ld * prodSigma N T4) := Nat.mul_le_mul hmono6 hlo4
        _ = ld * (x * x * (x * x) * (x * x)) *
              (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
    exact checkRangeLU_sound h_qpn hT5 hlo6 hhi_eul hudx_pos hpMin hcard hgt hrl6
  · have hm31' : x % 8 = 3 ∨ x % 3 = 1 := by
      simpa [Bool.or_eq_true, Nat.beq_eq] using hm31
    have hge4 : 4 ≤ N.factorization x :=
      qpn_exp_ge_four_of_mod h_qpn h3 hx_mem (by rcases hm31' with h | h <;> tauto)
    have hmono4 : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have h := sigma_pp_mono hx_prime hge4
      rw [sigma_pp_eq_four hx_prime] at h
      have h1 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
      have h2 : x ^ 4 = x * x * (x * x) := by ring
      rw [h1, h2] at h; exact h
    have hlo4' : (ln * (x * x * (x * x) + x * x * x + x * x + x + 1)) * prodPow N (insert x T4) ≤
        (ld * (x * x * (x * x))) * prodSigma N (insert x T4) := by
      rw [hP5, hS5]
      calc ln * (x * x * (x * x) + x * x * x + x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
          = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) *
            (ln * prodPow N T4) := by ring
        _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) *
            (ld * prodSigma N T4) := Nat.mul_le_mul hmono4 hlo4
        _ = ld * (x * x * (x * x)) * (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
    exact checkRangeLU_sound h_qpn hT5 hlo4' hhi_eul hudx_pos hpMin hcard hgt hrl4
  · by_cases hv2 : N.factorization x = 2
    · have hhi2 : prodSigma N (insert x T4) * (ud * (x * x)) ≤
          prodPow N (insert x T4) * (un * (x * x + x + 1)) := by
        rw [hP5, hS5, hv2, sigma_pp_eq_two hx_prime, sq]
        calc (x * x + x + 1) * prodSigma N T4 * (ud * (x * x))
            = (x * x + x + 1) * (x * x) * (prodSigma N T4 * ud) := by ring
          _ ≤ (x * x + x + 1) * (x * x) * (prodPow N T4 * un) := Nat.mul_le_mul_left _ hhi4
          _ = x * x * prodPow N T4 * (un * (x * x + x + 1)) := by ring
      exact checkRangeLU_sound h_qpn hT5 hlo2 hhi2
        (Nat.mul_pos hud_pos (Nat.mul_pos hx_prime.pos hx_prime.pos)) hpMin hcard hgt h2
    · have hge4 : 4 ≤ N.factorization x := by obtain ⟨k, hk⟩ := hx_even; omega
      have hmono4 : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
          (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
        have h := sigma_pp_mono hx_prime hge4
        rw [sigma_pp_eq_four hx_prime] at h
        have h1' : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = x * x * (x * x) + x * x * x + x * x + x + 1 := by ring
        have h2' : x ^ 4 = x * x * (x * x) := by ring
        rw [h1', h2'] at h; exact h
      have hlo4' : (ln * (x * x * (x * x) + x * x * x + x * x + x + 1)) * prodPow N (insert x T4) ≤
          (ld * (x * x * (x * x))) * prodSigma N (insert x T4) := by
        rw [hP5, hS5]
        calc ln * (x * x * (x * x) + x * x * x + x * x + x + 1) * (x ^ (N.factorization x) * prodPow N T4)
            = ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) *
              (ln * prodPow N T4) := by ring
          _ ≤ ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) *
              (ld * prodSigma N T4) := Nat.mul_le_mul hmono4 hlo4
          _ = ld * (x * x * (x * x)) * (sigma (x ^ (N.factorization x)) * prodSigma N T4) := by ring
      exact checkRangeLU_sound h_qpn hT5 hlo4' hhi_eul hudx_pos hpMin hcard hgt hcheck

lemma nat_tail_bound_le2 (S : Finset ℕ) (hi : ℕ) (hhi : 1 ≤ hi)
    (hcard : S.card ≤ 2) (hge : ∀ p ∈ S, hi + 1 ≤ p) :
    (∏ p ∈ S, p) * (hi * hi) ≤ (∏ p ∈ S, (p - 1)) * ((hi + 1) * (hi + 1)) := by
  have hS2 : ∀ p ∈ S, 2 ≤ p := fun p hp => by have := hge p hp; omega
  have h1 : ∀ p ∈ S, p * hi ≤ (p - 1) * (hi + 1) := by
    intro p hp
    have := hge p hp
    zify [show 1 ≤ p by omega]
    nlinarith
  have h_pos : ∀ p ∈ S, (0 : ℚ) < (p : ℚ) - 1 := by
    intro p hp; have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS2 p hp
    linarith
  have hhi_pos : (0 : ℚ) < (hi : ℚ) := by exact_mod_cast (show 0 < hi by omega)
  have h_each : ∀ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) ≤ ((hi : ℚ) + 1) / (hi : ℚ) := by
    intro p hp
    rw [div_le_div_iff₀ (h_pos p hp) hhi_pos]
    have hp1 : 1 ≤ p := by have := hS2 p hp; omega
    have hq : ((p * hi : ℕ) : ℚ) ≤ (((p - 1) * (hi + 1) : ℕ) : ℚ) := by exact_mod_cast h1 p hp
    push_cast [Nat.cast_sub hp1] at hq
    linarith
  have h_prod : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (((hi : ℚ) + 1) / (hi : ℚ)) ^ S.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos p hp))
    · exact h_each
  have h_ge1 : (1 : ℚ) ≤ ((hi : ℚ) + 1) / (hi : ℚ) := by
    rw [le_div_iff₀ hhi_pos]; linarith
  have h_pow : (((hi : ℚ) + 1) / (hi : ℚ)) ^ S.card ≤ (((hi : ℚ) + 1) / (hi : ℚ)) ^ 2 :=
    pow_le_pow_right₀ h_ge1 hcard
  have h_comb := le_trans h_prod h_pow
  have hS_div : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((∏ p ∈ S, p : ℕ) : ℚ) / ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1; apply Finset.prod_congr rfl; intro p hp
    have := hS2 p hp; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hS_pred_pos : (0 : ℚ) < ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => by have := hS2 p hp; omega)
  have h_rhs : (((hi : ℚ) + 1) / (hi : ℚ)) ^ 2 =
      ((((hi + 1) * (hi + 1) : ℕ) : ℚ)) / (((hi * hi : ℕ) : ℚ)) := by
    push_cast; field_simp [ne_of_gt hhi_pos]
  rw [hS_div, h_rhs, div_le_div_iff₀ hS_pred_pos
    (by exact_mod_cast Nat.mul_pos (show 0 < hi by omega) (show 0 < hi by omega))] at h_comb
  rw [mul_comm ((((hi + 1) * (hi + 1) : ℕ) : ℚ))] at h_comb
  exact_mod_cast h_comb

lemma checkTwoPrimeWheel_sound {α : Type} {useEuler : Bool} {N ln ld un ud pMin : ℕ} {T4 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (exceptions : BTree α)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ T4)
    (hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q)
    (lo hi : ℕ) (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi)
    (hcheck : checkTwoPrimeWheel useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1))
      ln ld un ud pMin exceptions lo hi p5 = true) :
    memBTree p5 exceptions = true := by
  unfold checkTwoPrimeWheel at hcheck
  simp only [cond_eq_ite] at hcheck
  have hblt1 : Nat.blt p5 lo = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
  have hblt2 : Nat.blt hi p5 = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
  simp only [hblt1, hblt2, Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hfast : checkTwoPrimeFast useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1)) ln ld un ud pMin p5 = true
  · exact absurd (checkTwoPrimeFast_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin
      hp5_mem hp5_not hcard_rem hgt_rem hfast) id
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcheck
    exact hcheck

lemma checkWheelBlock_sound {α : Type} {useEuler : Bool} {N ln ld un ud pMin : ℕ} {T4 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (exceptions : BTree α)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ T4)
    (hp5_ge7 : 7 ≤ p5)
    (hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q)
    (lo hi base : ℕ) (hbase_mod : base % 30 = 0)
    (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi)
    (hbase_le : base ≤ p5) (hp5_lt : p5 < base + 30)
    (hcheck : checkWheelBlock useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1))
      ln ld un ud pMin exceptions lo hi base = true) :
    memBTree p5 exceptions = true := by
  unfold checkWheelBlock at hcheck
  simp only [cond_eq_ite, nat_add_eq] at hcheck
  have hp5_prime := Nat.prime_of_mem_primeFactors hp5_mem
  have hm2 : p5 % 2 ≠ 0 := by
    intro h0; rcases hp5_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hm3 : p5 % 3 ≠ 0 := by
    intro h0; rcases hp5_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hm5 : p5 % 5 ≠ 0 := by
    intro h0; rcases hp5_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hr_eq : p5 = base + (p5 - base) := by omega
  have hr_lt : p5 - base < 30 := by omega
  have hr2 : (p5 - base) % 2 ≠ 0 := by omega
  have hr3 : (p5 - base) % 3 ≠ 0 := by omega
  have hr5 : (p5 - base) % 5 ≠ 0 := by omega
  have hcases : p5 = base + 1 ∨ p5 = base + 7 ∨ p5 = base + 11 ∨ p5 = base + 13 ∨
      p5 = base + 17 ∨ p5 = base + 19 ∨ p5 = base + 23 ∨ p5 = base + 29 := by
    have hr_lt' : p5 - base < 30 := hr_lt
    interval_cases h : p5 - base <;> omega
  have ite_and : ∀ {b c : Bool}, (if b = true then c else false) = true → b = true ∧ c = true := by
    intro b c h; cases b <;> simp at h ⊢; exact h
  obtain ⟨h1, hcheck⟩ := ite_and hcheck
  obtain ⟨h2, hcheck⟩ := ite_and hcheck
  obtain ⟨h3', hcheck⟩ := ite_and hcheck
  obtain ⟨h4, hcheck⟩ := ite_and hcheck
  obtain ⟨h5, hcheck⟩ := ite_and hcheck
  obtain ⟨h6, hcheck⟩ := ite_and hcheck
  obtain ⟨h7, h8⟩ := ite_and hcheck
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions _ hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h1
  · exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions _ hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h2
  · exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions _ hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h3'
  · exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions _ hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h4
  · exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions _ hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h5
  · exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions _ hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h6
  · exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions _ hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h7
  · exact checkTwoPrimeWheel_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions _ hp5_mem hp5_not hcard_rem hgt_rem lo hi hlo_le hp5_le_hi h8

lemma sweepWheel_sound {α : Type} {useEuler : Bool} {N ln ld un ud pMin : ℕ} {T4 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hT4 : T4 ⊆ N.primeFactors)
    (hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4)
    (hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un)
    (hud_pos : 0 < ud) (hpMin : pMin ≤ N)
    (exceptions : BTree α)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_not : p5 ∉ T4)
    (hp5_ge7 : 7 ≤ p5)
    (hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1)
    (hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q)
    (lo hi : ℕ) (hlo_le : lo ≤ p5) (hp5_le_hi : p5 ≤ hi) :
    ∀ d base,
      sweepWheel useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1)) ln ld un ud pMin exceptions lo hi d base = true →
      base % 30 = 0 → base ≤ p5 → p5 < base + 30 * Nat.shiftLeft 1 d →
      memBTree p5 exceptions = true := by
  intro d
  induction d with
  | zero =>
    intro base hcheck hbase_mod hbase_le hp5_lt_end
    have hshift : Nat.shiftLeft 1 0 = 1 := rfl
    rw [hshift] at hp5_lt_end
    unfold sweepWheel at hcheck
    simp only [cond_eq_ite] at hcheck
    have hblt : Nat.blt hi base = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hcheck
    exact checkWheelBlock_sound h_qpn h3 hT4 hlo4 hhi4 hud_pos hpMin exceptions
      p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem
      lo hi base hbase_mod hlo_le hp5_le_hi hbase_le (by omega) hcheck
  | succ d ih =>
    intro base hcheck hbase_mod hbase_le hp5_lt_end
    unfold sweepWheel at hcheck
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq] at hcheck
    have hblt : Nat.blt hi base = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases h1 : sweepWheel useEuler (∏ p ∈ T4, p) (∏ p ∈ T4, (p - 1)) ln ld un ud pMin exceptions lo hi d base with
    | false => rw [h1] at hcheck; simp at hcheck
    | true =>
      rw [h1] at hcheck
      simp only [↓reduceIte] at hcheck
      have hshift_eq : Nat.shiftLeft 1 (d + 1) = Nat.shiftLeft 1 d + Nat.shiftLeft 1 d := by
        have h1' : Nat.shiftLeft 1 (d + 1) = 1 * 2 ^ (d + 1) := Nat.shiftLeft_eq 1 (d + 1)
        have h2' : Nat.shiftLeft 1 d = 1 * 2 ^ d := Nat.shiftLeft_eq 1 d
        rw [h1', h2']; ring
      have hmid_mod : (base + 30 * Nat.shiftLeft 1 d) % 30 = 0 := by omega
      by_cases hlt_mid : p5 < base + 30 * Nat.shiftLeft 1 d
      · exact ih base h1 hbase_mod hbase_le hlt_mid
      · exact ih (base + 30 * Nat.shiftLeft 1 d) hcheck hmid_mod (by omega) (by rw [hshift_eq] at hp5_lt_end; omega)

lemma checkTwoPrimeSweepHeader_sound {α : Type} {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    {st : PartitionState} (hs : ValidState N st)
    {ln ld un ud lo hi depth : ℕ} {exceptions : BTree α}
    (hcheck : checkTwoPrimeSweepHeader st ln ld un ud lo hi depth exceptions = true) :
    ∃ p5 ∈ N.primeFactors,
      st.lastP < p5 ∧
      (∀ q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset, p5 ≤ q) ∧
      memBTree p5 exceptions = true := by
  unfold checkTwoPrimeSweepHeader at hcheck
  simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq,
    Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrem2, h7lo⟩, hld_pos⟩, hud_pos⟩, hln_le⟩, hun_ge⟩, _hu2⟩, hlt_lo⟩, hlo_hi⟩, hlm⟩, hhi_def⟩, hdepth⟩, hsweep⟩ := hcheck
  set T4 := (st.entries.map Entry.p).toFinset
  set Stail := N.primeFactors \ T4
  have hsub := validEntries_subset hs.entries_valid
  have hb := validEntries_bounds hs.entries_valid
  have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
  obtain ⟨heN, heD⟩ := eNumOf_eDenOf_eq hs.entries_valid
  rw [heN, heD] at hsweep
  have hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4 := by
    have h1 : ln * prodPow N T4 * lDenOf st.entries ≤ ld * prodSigma N T4 * lDenOf st.entries := by
      calc ln * prodPow N T4 * lDenOf st.entries
          = (ln * lDenOf st.entries) * prodPow N T4 := by ring
        _ ≤ (lNumOf st.entries * ld) * prodPow N T4 := Nat.mul_le_mul_right _ hln_le
        _ = ld * (lNumOf st.entries * prodPow N T4) := by ring
        _ ≤ ld * (lDenOf st.entries * prodSigma N T4) := Nat.mul_le_mul_left _ hb.2.2.2.1
        _ = ld * prodSigma N T4 * lDenOf st.entries := by ring
    exact Nat.le_of_mul_le_mul_right h1 hb.1
  have hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un := by
    have h1 : prodSigma N T4 * ud * uDenOf st.entries ≤ prodPow N T4 * un * uDenOf st.entries := by
      calc prodSigma N T4 * ud * uDenOf st.entries
          = (prodSigma N T4 * uDenOf st.entries) * ud := by ring
        _ ≤ (prodPow N T4 * uNumOf st.entries) * ud := Nat.mul_le_mul_right _ hb.2.2.2.2
        _ = prodPow N T4 * (uNumOf st.entries * ud) := by ring
        _ ≤ prodPow N T4 * (un * uDenOf st.entries) := Nat.mul_le_mul_left _ hun_ge
        _ = prodPow N T4 * un * uDenOf st.entries := by ring
    exact Nat.le_of_mul_le_mul_right h1 hb.2.1
  have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_eq, hrem2]; omega)
  set p5 := Stail.min' hne
  have hp5_in : p5 ∈ Stail := Finset.min'_mem Stail hne
  have hp5_mem : p5 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp5_in).1
  have hp5_not : p5 ∉ T4 := (Finset.mem_sdiff.mp hp5_in).2
  have hp5_gt : st.lastP < p5 := validState_tail_gt hs hp5_in
  have hp5_min : ∀ q ∈ Stail, p5 ≤ q := fun q hq => Finset.min'_le Stail q hq
  by_cases hp5_lt_lo : p5 < lo
  · exfalso
    rcases hlm with hle_last | hab
    · omega
    · exact abundant_at_upper_bound h_qpn hsub hlo4 hpMin hp5_mem hp5_not (by omega) hab
  · by_cases hp5_gt_hi : hi < p5
    · exfalso
      have hhi_ge1 : 1 ≤ hi := by omega
      have hge_all : ∀ q ∈ Stail, hi + 1 ≤ q := fun q hq => by have := hp5_min q hq; omega
      have hcard2 : Stail.card ≤ 2 := by rw [hs.rem_eq, hrem2]
      have h_eb := nat_tail_bound_le2 Stail hi hhi_ge1 hcard2 hge_all
      have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
        qpn_tail_prod_euler
      have hS_pred_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
        Finset.prod_pos fun q hq => by have := hge_all q hq; omega
      have htail : prodSigma N Stail * (hi * hi) ≤ prodPow N Stail * ((hi + 1) * (hi + 1)) := by
        have h1 : prodSigma N Stail * (hi * hi) * (∏ p ∈ Stail, (p - 1)) ≤
            prodPow N Stail * ((hi + 1) * (hi + 1)) * (∏ p ∈ Stail, (p - 1)) := by
          calc prodSigma N Stail * (hi * hi) * (∏ p ∈ Stail, (p - 1))
              = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * (hi * hi) := by ring
            _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * (hi * hi) := Nat.mul_le_mul_right _ h_eul
            _ = prodPow N Stail * ((∏ p ∈ Stail, p) * (hi * hi)) := by ring
            _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * ((hi + 1) * (hi + 1))) :=
                Nat.mul_le_mul_left _ h_eb
            _ = prodPow N Stail * ((hi + 1) * (hi + 1)) * (∏ p ∈ Stail, (p - 1)) := by ring
        exact Nat.le_of_mul_le_mul_right h1 hS_pred_pos
      have hbound : un * ((hi + 1) * (hi + 1)) ≤ 2 * ud * (hi * hi) := by
        have h1 : un * ((hi + 1) * (hi + 1)) = un * (hi + 1) * (hi + 1) := by ring
        have h2 : 2 * ud * (hi * hi) = 2 * ud * hi * hi := by ring
        omega
      exact qpn_deficient_contra h_qpn hsub hud_pos hhi4 (Nat.mul_pos (by omega) (by omega)) htail hbound
    · refine ⟨p5, hp5_mem, hp5_gt, hp5_min, ?_⟩
      set base0 := 30 * (lo / 30)
      have hbase0_mod : base0 % 30 = 0 := by dsimp only [base0]; omega
      have hbase0_le : base0 ≤ p5 := by dsimp only [base0]; omega
      have hp5_ge7 : 7 ≤ p5 := by omega
      have hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1 := by
        have hdiff_eq : N.primeFactors \ insert p5 T4 = Stail.erase p5 := by
          ext q; simp [Stail, and_left_comm]
        rw [hdiff_eq, Finset.card_erase_of_mem hp5_in, hs.rem_eq, hrem2]
      have hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q := by
        intro q hq
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hq
        have hq_in : q ∈ Stail := Finset.mem_sdiff.mpr ⟨hq.1, hq.2.2⟩
        have hle := hp5_min q hq_in
        omega
      have h1_le_N : 1 ≤ N := by have := h_qpn.1; omega
      split_ifs at hsweep with hbig1 hbig2 hbig3
      · exact sweepWheel_sound h_qpn h3 hsub hlo4 hhi4 hud_pos (by omega) exceptions
          p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem lo hi (by omega) (by omega) depth base0
          hsweep hbase0_mod hbase0_le (by omega)
      · exact sweepWheel_sound h_qpn h3 hsub hlo4 hhi4 hud_pos (by omega) exceptions
          p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem lo hi (by omega) (by omega) depth base0
          hsweep hbase0_mod hbase0_le (by omega)
      · exact sweepWheel_sound h_qpn h3 hsub hlo4 hhi4 hud_pos (by omega) exceptions
          p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem lo hi (by omega) (by omega) depth base0
          hsweep hbase0_mod hbase0_le (by omega)
      · exact sweepWheel_sound h_qpn h3 hsub hlo4 hhi4 hud_pos h1_le_N exceptions
          p5 hp5_mem hp5_not hp5_ge7 hcard_rem hgt_rem lo hi (by omega) (by omega) depth base0
          hsweep hbase0_mod hbase0_le (by omega)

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

lemma abundant_at_upper_bound {N lNum lDen pMin p hi : ℕ} {T : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT : T ⊆ N.primeFactors)
    (hlo : lNum * prodPow N T ≤ lDen * prodSigma N T)
    (hpMin : pMin ≤ N)
    (hp_mem : p ∈ N.primeFactors) (hp_not : p ∉ T)
    (hp_le : p ≤ hi)
    (hab : isAbundantNat (lNum * (hi * hi + hi + 1)) (lDen * (hi * hi)) pMin = true) :
    False := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_ge2 := qpn_factorization_ge_two h_qpn hp_mem
  have hT' : insert p T ⊆ N.primeFactors := Finset.insert_subset hp_mem hT
  have hP' : prodPow N (insert p T) = p ^ (N.factorization p) * prodPow N T := by
    rw [prodPow, Finset.prod_insert hp_not]; rfl
  have hS' : prodSigma N (insert p T) = sigma (p ^ (N.factorization p)) * prodSigma N T := by
    rw [prodSigma, Finset.prod_insert hp_not]; rfl
  have hsig_p : (p * p + p + 1) * p ^ (N.factorization p) ≤
      (p * p) * sigma (p ^ (N.factorization p)) := by
    have h1 := sigma_pp_mono hp_prime hp_ge2
    rw [sigma_pp_eq_two hp_prime] at h1
    simpa [pow_two] using h1
  have hdec := quad_ratio_decreasing hp_le
  have hhi_p : (hi * hi + hi + 1) * p ^ (N.factorization p) ≤
      (hi * hi) * sigma (p ^ (N.factorization p)) := by
    have hp2_pos : 0 < p * p := Nat.mul_pos hp_prime.pos hp_prime.pos
    have h1 : (hi * hi + hi + 1) * p ^ (N.factorization p) * (p * p) ≤
        (hi * hi) * sigma (p ^ (N.factorization p)) * (p * p) := by
      calc (hi * hi + hi + 1) * p ^ (N.factorization p) * (p * p)
          = ((hi * hi + hi + 1) * (p * p)) * p ^ (N.factorization p) := by ring
        _ ≤ ((p * p + p + 1) * (hi * hi)) * p ^ (N.factorization p) := Nat.mul_le_mul_right _ hdec
        _ = (hi * hi) * ((p * p + p + 1) * p ^ (N.factorization p)) := by ring
        _ ≤ (hi * hi) * ((p * p) * sigma (p ^ (N.factorization p))) := Nat.mul_le_mul_left _ hsig_p
        _ = (hi * hi) * sigma (p ^ (N.factorization p)) * (p * p) := by ring
    exact Nat.le_of_mul_le_mul_right h1 hp2_pos
  have hlo' : (lNum * (hi * hi + hi + 1)) * prodPow N (insert p T) ≤
      (lDen * (hi * hi)) * prodSigma N (insert p T) := by
    rw [hP', hS']
    calc (lNum * (hi * hi + hi + 1)) * (p ^ (N.factorization p) * prodPow N T)
        = (lNum * prodPow N T) * ((hi * hi + hi + 1) * p ^ (N.factorization p)) := by ring
      _ ≤ (lDen * prodSigma N T) * ((hi * hi) * sigma (p ^ (N.factorization p))) :=
          Nat.mul_le_mul hlo hhi_p
      _ = (lDen * (hi * hi)) * (sigma (p ^ (N.factorization p)) * prodSigma N T) := by ring
  obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
  exact qpn_abundant_contra h_qpn hT' hlo' hpMin hgt hgap

private lemma allFixed_prodPow_eq {N : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodPow N (es.map Entry.p).toFinset = lDenOf es := by
  induction es with
  | nil => simp [prodPow, lDenOf]
  | cons a as ih =>
    unfold allFixed at hfix
    simp only [Bool.and_eq_true] at hfix
    have hnodup := List.nodup_cons.mp hv.1
    have has : ValidEntries N as := ⟨hnodup.2, fun z hz => hv.2 z (List.mem_cons_of_mem _ hz)⟩
    have ha_not : a.p ∉ (as.map Entry.p).toFinset := by simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map Entry.p).toFinset = insert a.p (as.map Entry.p).toFinset := by
      simp [List.toFinset_cons]
    rw [hset, prodPow, Finset.prod_insert ha_not]
    change a.p ^ (N.factorization a.p) * prodPow N (as.map Entry.p).toFinset = a.p ^ a.e * lDenOf as
    rw [(hv.2 a (List.mem_cons_self ..)).2.2 hfix.1, ih has hfix.2]

private lemma allFixed_prodSigma_eq {N : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodSigma N (es.map Entry.p).toFinset = lNumOf es := by
  induction es with
  | nil => simp [prodSigma, lNumOf]
  | cons a as ih =>
    unfold allFixed at hfix
    simp only [Bool.and_eq_true] at hfix
    have hnodup := List.nodup_cons.mp hv.1
    have has : ValidEntries N as := ⟨hnodup.2, fun z hz => hv.2 z (List.mem_cons_of_mem _ hz)⟩
    have ha_not : a.p ∉ (as.map Entry.p).toFinset := by simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map Entry.p).toFinset = insert a.p (as.map Entry.p).toFinset := by
      simp [List.toFinset_cons]
    rw [hset, prodSigma, Finset.prod_insert ha_not]
    change sigma (a.p ^ (N.factorization a.p)) * prodSigma N (as.map Entry.p).toFinset =
      sigmaPP a.p a.e * lNumOf as
    rw [(hv.2 a (List.mem_cons_self ..)).2.2 hfix.1,
      sigmaPP_eq_sigma (Nat.prime_of_mem_primeFactors (hv.2 a (List.mem_cons_self ..)).1),
      ih has hfix.2]

lemma checkP7Wit_sound {N lNum lDen uNum uDen pMin x : ℕ} {es : List Entry} {w : P7Witness}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hv : ValidEntries N es)
    (hlo : lNum * prodPow N (es.map Entry.p).toFinset ≤
      lDen * prodSigma N (es.map Entry.p).toFinset)
    (hhi : prodSigma N (es.map Entry.p).toFinset * uDen ≤
      prodPow N (es.map Entry.p).toFinset * uNum)
    (huDen : 0 < uDen) (hpMin : pMin ≤ N)
    (hx_mem : x ∈ N.primeFactors) (hx_not : x ∉ (es.map Entry.p).toFinset)
    (hdiff : N.primeFactors \ (es.map Entry.p).toFinset = {x})
    (hcheck : checkP7Wit es lNum lDen uNum uDen pMin x w = true) :
    False := by
  have hx_prime := Nat.prime_of_mem_primeFactors hx_mem
  have hsub := validEntries_subset hv
  have hT' : insert x (es.map Entry.p).toFinset ⊆ N.primeFactors := Finset.insert_subset hx_mem hsub
  have hP' : prodPow N (insert x (es.map Entry.p).toFinset) =
      x ^ (N.factorization x) * prodPow N (es.map Entry.p).toFinset := by
    rw [prodPow, Finset.prod_insert hx_not]; rfl
  have hS' : prodSigma N (insert x (es.map Entry.p).toFinset) =
      sigma (x ^ (N.factorization x)) * prodSigma N (es.map Entry.p).toFinset := by
    rw [prodSigma, Finset.prod_insert hx_not]; rfl
  have hab_of_ge4 : 4 ≤ N.factorization x →
      isAbundantNat
        (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1))
        (lDen * (x * x * (x * x))) pMin = true → False := by
    intro hge4 hab
    have hsig4 : (x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x) ≤
        (x * x * (x * x)) * sigma (x ^ (N.factorization x)) := by
      have h1 := sigma_pp_mono hx_prime hge4
      rw [sigma_pp_eq_four hx_prime] at h1
      have ha : x * x * (x * x) + x * x * x + x * x + x + 1 = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by ring
      have hb : x * x * (x * x) = x ^ 4 := by ring
      rw [ha, hb]; exact h1
    have hlo' : (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1)) *
          prodPow N (insert x (es.map Entry.p).toFinset) ≤
        (lDen * (x * x * (x * x))) * prodSigma N (insert x (es.map Entry.p).toFinset) := by
      rw [hP', hS']
      calc (lNum * (x * x * (x * x) + x * x * x + x * x + x + 1)) *
            (x ^ (N.factorization x) * prodPow N (es.map Entry.p).toFinset)
          = (lNum * prodPow N (es.map Entry.p).toFinset) *
            ((x * x * (x * x) + x * x * x + x * x + x + 1) * x ^ (N.factorization x)) := by ring
        _ ≤ (lDen * prodSigma N (es.map Entry.p).toFinset) *
            ((x * x * (x * x)) * sigma (x ^ (N.factorization x))) := Nat.mul_le_mul hlo hsig4
        _ = (lDen * (x * x * (x * x))) *
            (sigma (x ^ (N.factorization x)) * prodSigma N (es.map Entry.p).toFinset) := by ring
    obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hab
    exact qpn_abundant_contra h_qpn hT' hlo' hpMin hgt hgap
  cases w with
  | comp d =>
    unfold checkP7Wit at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcheck
    obtain ⟨⟨hd1, hdx⟩, hmod⟩ := hcheck
    rcases hx_prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega
  | minExp =>
    unfold checkP7Wit at hcheck
    simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨hcond, hab⟩ := hcheck
    have hge4 : 4 ≤ N.factorization x :=
      qpn_exp_ge_four_of_mod h_qpn h3 hx_mem (by rcases hcond with (h | h) | h <;> tauto)
    exact hab_of_ge4 hge4 hab
  | split2 =>
    unfold checkP7Wit at hcheck
    simp only [nat_add_eq, nat_mul_eq, Bool.and_eq_true, Nat.ble_eq] at hcheck
    obtain ⟨hdef2, hab4⟩ := hcheck
    have hge2 := qpn_factorization_ge_two h_qpn hx_mem
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
    by_cases heq2 : N.factorization x = 2
    · have htail : prodSigma N (N.primeFactors \ (es.map Entry.p).toFinset) * (x * x) ≤
          prodPow N (N.primeFactors \ (es.map Entry.p).toFinset) * (x * x + x + 1) := by
        rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton, heq2,
          sigma_pp_eq_two hx_prime, pow_two]
        linarith
      exact qpn_deficient_contra h_qpn hsub huDen hhi (Nat.mul_pos hx_prime.pos hx_prime.pos) htail hdef2
    · exact hab_of_ge4 (by omega) hab4
  | modM =>
    unfold checkP7Wit at hcheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_beq_false_iff] at hcheck
    obtain ⟨⟨hfix, hx1⟩, hne1⟩ := hcheck
    have hmod_eq := sigmaModList_sound hv hfix (x := x)
    have hmod_one := qpn_sigma_prefix_mod_last h_qpn hsub hx_mem hdiff hx1
    rw [hmod_eq] at hmod_one
    exact hne1 hmod_one
  | disc s =>
    unfold checkP7Wit at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hfix, hS_lt⟩, hS_ge1⟩, hs_lt⟩, hd_lt⟩, hab4⟩ := hcheck
    have hge2 := qpn_factorization_ge_two h_qpn hx_mem
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x
    by_cases heq2 : N.factorization x = 2
    · have hM_eq : prodPow N (es.map Entry.p).toFinset = lDenOf es := allFixed_prodPow_eq hv hfix
      have hS_eq : prodSigma N (es.map Entry.p).toFinset = lNumOf es := allFixed_prodSigma_eq hv hfix
      have hN_eq : N = lDenOf es * (x * x) := by
        have hsp := prodPow_split h_qpn.1.ne' hsub
        rw [hM_eq, hdiff, prodPow, Finset.prod_singleton, heq2, pow_two] at hsp
        exact hsp
      have hsig_eq : sigma N = lNumOf es * (x * x + x + 1) := by
        have hsp := sigma_split h_qpn.1.ne' hsub
        rw [hS_eq, hdiff, prodSigma, Finset.prod_singleton, heq2, sigma_pp_eq_two hx_prime] at hsp
        exact hsp
      have hqpn_eq : lNumOf es * (x * x + x + 1) = 2 * (lDenOf es * (x * x)) + 1 := by
        rw [← hsig_eq, ← hN_eq, h_qpn.2]
      set M := lDenOf es
      set S := lNumOf es
      set A := 2 * M - S
      set D := S * S + 4 * (A * (S - 1))
      have hsq : (2 * A * x - S) ^ 2 = D := by
        have hA_eq : (A : ℤ) = 2 * (M : ℤ) - (S : ℤ) := by
          dsimp only [A]; omega
        have hS1_eq : ((S - 1 : ℕ) : ℤ) = (S : ℤ) - 1 := by omega
        have hqpn_z : (S : ℤ) * ((x : ℤ) * (x : ℤ) + (x : ℤ) + 1) =
            2 * ((M : ℤ) * ((x : ℤ) * (x : ℤ))) + 1 := by exact_mod_cast hqpn_eq
        have hquad_z : (A : ℤ) * ((x : ℤ) * (x : ℤ)) = (S : ℤ) * (x : ℤ) + ((S : ℤ) - 1) := by
          linear_combination ((x : ℤ) * (x : ℤ)) * hA_eq - hqpn_z
        have hD_z : (D : ℤ) = (S : ℤ) * (S : ℤ) + 4 * ((A : ℤ) * ((S : ℤ) - 1)) := by
          dsimp only [D]
          push_cast [hS1_eq]
          rfl
        have hge_S : S ≤ 2 * A * x := by
          have hx1 : (1 : ℤ) ≤ (x : ℤ) := by
            have := hx_prime.two_le; exact_mod_cast (show 1 ≤ x by omega)
          have hA1 : (1 : ℤ) ≤ (A : ℤ) := by
            have : 1 ≤ A := by dsimp only [A]; omega
            exact_mod_cast this
          have hS1 : (1 : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS_ge1
          have hge_z : (S : ℤ) ≤ 2 * (A : ℤ) * (x : ℤ) := by
            nlinarith only [hquad_z, hx1, hA1, hS1]
          exact_mod_cast hge_z
        have h_z : ((2 * A * x - S : ℕ) : ℤ) ^ 2 = (D : ℤ) := by
          have hsub_z : ((2 * A * x - S : ℕ) : ℤ) = 2 * (A : ℤ) * (x : ℤ) - (S : ℤ) := by
            rw [Nat.cast_sub hge_S]
            push_cast
            ring
          rw [hsub_z, hD_z]
          linear_combination 4 * (A : ℤ) * hquad_z
        exact_mod_cast h_z
      set t := 2 * A * x - S
      have ht_sq : t * t = D := by simpa [sq] using hsq
      have ht_gt : s < t := by nlinarith only [ht_sq, hs_lt]
      have ht_lt : t < s + 1 := by nlinarith only [ht_sq, hd_lt]
      omega
    · exact hab_of_ge4 (by omega) hab4
  | oddSpecial =>
    unfold checkP7Wit at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨⟨hfix4, hx4⟩, heven⟩ := hcheck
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
        · exact hsub hm
    have hspec_eq : specialFactors N =
        (es.map Entry.p).toFinset.filter (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2) := by
      unfold specialFactors
      rw [h_union, Finset.filter_insert]
      have hx_not1 : ¬ (x % 4 = 1 ∧ N.factorization x % 4 = 2) := by omega
      simp [hx_not1]
    have hodd := qpn_odd_special_factors h_qpn
    rw [hspec_eq, hcount] at hodd
    rcases hodd with ⟨k, hk⟩
    omega

lemma checkP7Range_sound {N lNum lDen uNum uDen pMin p7 : ℕ} {es : List Entry}
    {wits : List (Nat × P7Witness)}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hv : ValidEntries N es)
    (hlo : lNum * prodPow N (es.map Entry.p).toFinset ≤
      lDen * prodSigma N (es.map Entry.p).toFinset)
    (hhi : prodSigma N (es.map Entry.p).toFinset * uDen ≤
      prodPow N (es.map Entry.p).toFinset * uNum)
    (huDen : 0 < uDen) (hpMin : pMin ≤ N)
    (hp7_mem : p7 ∈ N.primeFactors) (hp7_not : p7 ∉ (es.map Entry.p).toFinset)
    (hdiff : N.primeFactors \ (es.map Entry.p).toFinset = {p7}) :
    ∀ steps start, start ≤ p7 → p7 < start + steps →
      checkP7Range es lNum lDen uNum uDen pMin wits steps start = true → False := by
  intro steps
  induction steps with
  | zero => intro start h1 h2 _; omega
  | succ steps ih =>
    intro start h1 h2 hcheck
    unfold checkP7Range at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    by_cases hpeq : p7 = start
    · subst hpeq
      have hp7_prime := Nat.prime_of_mem_primeFactors hp7_mem
      have hns : isSmallComp p7 = false := by
        cases hsc : isSmallComp p7
        · rfl
        · exact absurd hp7_prime (not_prime_of_isSmallComp hsc)
      have hnc : isComposite p7 = false := by
        cases hsc : isComposite p7
        · rfl
        · exact absurd hp7_prime (not_prime_of_isComposite hsc)
      simp only [hns, hnc, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases hlu : lookupP7Wit p7 wits with
      | none => rw [hlu] at hcheck; simp at hcheck
      | some w =>
        rw [hlu] at hcheck
        dsimp only at hcheck
        cases hcw : checkP7Wit es lNum lDen uNum uDen pMin p7 w with
        | false => simp [hcw] at hcheck
        | true =>
          exact checkP7Wit_sound h_qpn h3 hv hlo hhi huDen hpMin hp7_mem hp7_not hdiff hcw
    · split_ifs at hcheck
      all_goals exact ih (start + 1) (by omega) (by omega) hcheck

lemma checkLastPrimeRange_sound {N lo hi : ℕ} {st : PartitionState}
    {wits : List (Nat × P7Witness)}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hs : ValidState N st)
    (hcheck : checkLastPrimeRange st lo hi wits = true) :
    False := by
  unfold checkLastPrimeRange at hcheck
  simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hcheck
  obtain ⟨⟨⟨hrem1, hlt_lo⟩, hhi_def⟩, hbody⟩ := hcheck
  set Tpref := (st.entries.map Entry.p).toFinset
  set Stail := N.primeFactors \ Tpref
  have hsub := validEntries_subset hs.entries_valid
  have hb := validEntries_bounds hs.entries_valid
  have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
  have hcard1 : Stail.card = 1 := by rw [hs.rem_eq, hrem1]
  obtain ⟨p7, hdiff⟩ := Finset.card_eq_one.mp hcard1
  have hp7_in : p7 ∈ Stail := by rw [hdiff]; exact Finset.mem_singleton_self p7
  have hp7_mem : p7 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp7_in).1
  have hp7_not : p7 ∉ Tpref := (Finset.mem_sdiff.mp hp7_in).2
  have hp7_gt : st.lastP < p7 := validState_tail_gt hs hp7_in
  have hp7_prime := Nat.prime_of_mem_primeFactors hp7_mem
  by_cases hgt_hi : hi < p7
  · have hhi_pos : 0 < hi := by
      by_contra h0
      have hhi0 : hi = 0 := by omega
      rw [hhi0, mul_zero] at hhi_def
      have hu_pos : 0 < uNumOf st.entries := by
        by_contra hu0
        have : uNumOf st.entries = 0 := by omega
        have hhi' : prodSigma N Tpref * uDenOf st.entries ≤ prodPow N Tpref * uNumOf st.entries :=
          hb.2.2.2.2
        rw [this, mul_zero] at hhi'
        have hS_pos : 0 < prodSigma N Tpref := by
          rw [← sigma_prodPow hsub]
          exact lt_of_lt_of_le (prodPow_pos Tpref hsub) (sigma_ge_self (prodPow_pos Tpref hsub))
        have := Nat.mul_pos hS_pos hb.2.1; omega
      omega
    have hbound : uNumOf st.entries * p7 ≤ 2 * uDenOf st.entries * (p7 - 1) := by
      have hp7_ge : hi + 1 ≤ p7 := by omega
      have hstep : p7 * hi ≤ (p7 - 1) * (hi + 1) := by
        zify [show 1 ≤ p7 by have := hp7_prime.two_le; omega]; nlinarith
      have h1 : uNumOf st.entries * p7 * hi ≤ 2 * uDenOf st.entries * (p7 - 1) * hi := by
        calc uNumOf st.entries * p7 * hi
            = uNumOf st.entries * (p7 * hi) := by ring
          _ ≤ uNumOf st.entries * ((p7 - 1) * (hi + 1)) := Nat.mul_le_mul_left _ hstep
          _ = (uNumOf st.entries * (hi + 1)) * (p7 - 1) := by ring
          _ ≤ (2 * uDenOf st.entries * hi) * (p7 - 1) := Nat.mul_le_mul_right _ hhi_def
          _ = 2 * uDenOf st.entries * (p7 - 1) * hi := by ring
      exact Nat.le_of_mul_le_mul_right h1 hhi_pos
    have htail : prodSigma N Stail * (p7 - 1) ≤ prodPow N Stail * p7 := by
      rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
      exact le_of_lt (sigma_pp_lt_euler hp7_prime)
    exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2
      (by have := hp7_prime.two_le; omega) htail hbound
  · by_cases hhi_lt_lo : hi < lo
    · simp only [hhi_lt_lo, ↓reduceIte, Bool.or_eq_true, Nat.ble_eq] at hbody
      rcases hbody with hle_last | hab
      · omega
      · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp7_mem hp7_not (by omega) hab
    · simp only [hhi_lt_lo, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hbody
      obtain ⟨hlm, hrange⟩ := hbody
      by_cases hp7_lt_lo : p7 < lo
      · rcases hlm with hle_last | hab
        · omega
        · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp7_mem hp7_not (by omega) hab
      · exact checkP7Range_sound h_qpn h3 hs.entries_valid hb.2.2.2.1 hb.2.2.2.2 hb.2.1 hpMin
          hp7_mem hp7_not hdiff (hi - lo + 1) lo (by omega) (by omega) hrange

lemma applyMultilinearLifts_valid {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    ∀ (lifts : List (Nat × Nat × List (Nat × ExpWitness))) {st : PartitionState} {es' : List Entry},
      applyMultilinearLifts lifts st.entries = some es' →
      ValidState N st →
      ValidState N { st with entries := es' } := by
  intro lifts
  induction lifts with
  | nil =>
    intro st es' hml hs
    simp only [applyMultilinearLifts, Option.some.injEq] at hml
    subst hml; exact hs
  | cons lift rest ih =>
    intro st es' hml hs
    rcases lift with ⟨idx, eNext, wits⟩
    unfold applyMultilinearLifts at hml
    simp only [cond_eq_ite, nat_sub_eq, nat_div_eq, nat_mod_eq] at hml
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hml; cases hml
    | some x =>
      rw [hget] at hml
      simp only at hml
      split_ifs at hml with hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcond
      obtain ⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩ := hcond
      have hx_mem : x ∈ st.entries := List.mem_of_getElem? hget
      have hx_v := hs.entries_valid.2 x hx_mem
      have hv_even := qpn_factorization_even h_qpn x.p
      have hge_next : eNext ≤ N.factorization x.p := by
        by_contra hlt_next
        have hhi : N.factorization x.p < x.e + 2 * ((eNext - x.e) / 2) := by omega
        exact checkEvenRange_sound h_qpn h3 hs.entries_valid hx_v.1
          ((eNext - x.e) / 2) x.e (by omega) hrange
          (N.factorization x.p) hx_v.2.1 hhi hv_even rfl
      obtain ⟨hv', hmap', hmem'⟩ := @updateEntry_valid N idx eNext false st.entries x
        hs.entries_valid hget hge_next (fun h => by cases h)
      have hs1 : ValidState N { st with entries := updateEntry idx eNext false st.entries } :=
        ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
         by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
      exact ih (st := { st with entries := updateEntry idx eNext false st.entries }) hml hs1

/-! ### Part 6: Leaf, Monolithic, Skeleton, and Sharded Soundness Theorems -/

lemma checkLeaf_sound {N : ℕ} {reason : LeafReason} {st : PartitionState}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hs : ValidState N st)
    (hcheck : checkLeaf reason st = true) :
    False := by
  cases reason with
  | abundant =>
    unfold checkLeaf at hcheck
    obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
    have hsub := validEntries_subset hs.entries_valid
    have hlo := (validEntries_bounds hs.entries_valid).2.2.2.1
    have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
    exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap
  | abundancyStarvation qs T =>
    unfold checkLeaf at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq,
      Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hcheck
    obtain ⟨⟨⟨⟨hlen, hltT⟩, hrange⟩, hcomp⟩, hbound⟩ := hcheck
    set Tpref := (st.entries.map Entry.p).toFinset
    set Stail := N.primeFactors \ Tpref
    have hsub := validEntries_subset hs.entries_valid
    have hb := validEntries_bounds hs.entries_valid
    have hS2 : ∀ p ∈ Stail, 2 ≤ p := fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).two_le
    have hT2 : 2 ≤ T := by
      by_cases hlt2 : T < 2
      · have hlp0 : st.lastP = 0 := by omega
        have hT1 : T = 1 := by omega
        have hqs_nil : qs = [] := by
          cases qs with
          | nil => rfl
          | cons q _ =>
            have hq := allInRange_sound hrange q (List.mem_cons_self ..)
            omega
        subst hqs_nil
        simp [prodList, prodPredList] at hbound
        have hcard0 : Stail.card = 0 := by rw [hs.rem_eq, ← hlen]; rfl
        have hemp : Stail = ∅ := Finset.card_eq_zero.mp hcard0
        have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact absurd (qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)) id
      · omega
    have hqs_ge2 : ∀ q ∈ qs, 2 ≤ q ∧ q < T := by
      intro q hq
      have hr := allInRange_sound hrange q hq
      refine ⟨?_, hr.2⟩
      by_cases hq1 : q < 2
      · have : q = 1 := by omega
        have hlp0 : st.lastP = 0 := by omega
        have hsub0 : ∀ x ∈ st.entries, x.p = 0 := fun x hx => by have := hs.entries_le_last x hx; omega
        cases hes : st.entries with
        | nil =>
          subst this
          have hq_pos : 0 < uNumOf [] * prodList qs := by
            have : ∀ r ∈ qs, 0 < r := fun r hr => by have := allInRange_sound hrange r hr; omega
            have hpl : 0 < prodList qs := by
              clear hbound hcomp hlen hrange hq
              induction qs with
              | nil => simp [prodList]
              | cons a as ih =>
                unfold prodList; simp only [nat_mul_eq]
                exact Nat.mul_pos (this a (List.mem_cons_self ..)) (ih fun r hr => this r (List.mem_cons_of_mem _ hr))
            simpa [uNumOf] using hpl
          have hpd0 : prodPredList qs = 0 := by
            clear hbound hcomp hlen hrange hq_pos
            induction qs with
            | nil => simp at hq
            | cons a as ih =>
              rcases List.mem_cons.mp hq with rfl | hq'
              · simp [prodPredList]
              · unfold prodPredList; simp only [nat_mul_eq, ih hq', mul_zero]
          rw [hes, hpd0, mul_zero] at hbound
          omega
        | cons x _ =>
          have hx0 := hsub0 x (by rw [hes]; exact List.mem_cons_self ..)
          have hxp := Nat.prime_of_mem_primeFactors (hs.entries_valid.2 x (by rw [hes]; exact List.mem_cons_self ..)).1
          have := hxp.two_le; omega
      · omega
    have h_head : ∀ p ∈ Stail, p < T → p ∈ qs := by
      intro p hp hpT
      have hgt := validState_tail_gt hs hp
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
      exact checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp p (by omega) (by omega) hp_prime
    have hcard_le : Stail.card ≤ qs.length := by rw [hs.rem_eq, hlen]
    have h_eb := nat_euler_head_tail_bound Stail qs T hT2 hS2 h_head hqs_ge2 hcard_le
    have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
      qpn_tail_prod_euler
    have h_pred_S_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
      Finset.prod_pos fun p hp => by have := hS2 p hp; omega
    have htail : prodSigma N Stail * prodPredList qs ≤ prodPow N Stail * prodList qs := by
      have h1 : prodSigma N Stail * prodPredList qs * (∏ p ∈ Stail, (p - 1)) ≤
          prodPow N Stail * prodList qs * (∏ p ∈ Stail, (p - 1)) := by
        calc prodSigma N Stail * prodPredList qs * (∏ p ∈ Stail, (p - 1))
            = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * prodPredList qs := by ring
          _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * prodPredList qs := Nat.mul_le_mul_right _ h_eul
          _ = prodPow N Stail * ((∏ p ∈ Stail, p) * prodPredList qs) := by ring
          _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * prodList qs) := Nat.mul_le_mul_left _ h_eb
          _ = prodPow N Stail * prodList qs * (∏ p ∈ Stail, (p - 1)) := by ring
      exact Nat.le_of_mul_le_mul_right h1 h_pred_S_pos
    have hqDen_pos : 0 < prodPredList qs := prodPredList_pos (fun q hq => (hqs_ge2 q hq).1)
    exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 hqDen_pos htail hbound
  | tailStarvation =>
    unfold checkLeaf at hcheck
    simp only [nat_add_eq, nat_mul_eq, nat_pow_eq, Bool.and_eq_true, Nat.ble_eq] at hcheck
    obtain ⟨hlast1, hbound⟩ := hcheck
    set Tpref := (st.entries.map Entry.p).toFinset
    set Stail := N.primeFactors \ Tpref
    have hsub := validEntries_subset hs.entries_valid
    have hb := validEntries_bounds hs.entries_valid
    have hS_ge : ∀ p ∈ Stail, st.lastP + 1 ≤ p := fun p hp => validState_tail_gt hs hp
    have h_unif := nat_uniform_tail_bound Stail st.lastP hlast1 hS_ge
    rw [hs.rem_eq] at h_unif
    have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
      qpn_tail_prod_euler
    have h_pred_S_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
      Finset.prod_pos fun p hp => by have := hS_ge p hp; omega
    have htail : prodSigma N Stail * st.lastP ^ st.rem ≤
        prodPow N Stail * (st.lastP + 1) ^ st.rem := by
      have h1 : prodSigma N Stail * st.lastP ^ st.rem * (∏ p ∈ Stail, (p - 1)) ≤
          prodPow N Stail * (st.lastP + 1) ^ st.rem * (∏ p ∈ Stail, (p - 1)) := by
        calc prodSigma N Stail * st.lastP ^ st.rem * (∏ p ∈ Stail, (p - 1))
            = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * st.lastP ^ st.rem := by ring
          _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * st.lastP ^ st.rem := Nat.mul_le_mul_right _ h_eul
          _ = prodPow N Stail * ((∏ p ∈ Stail, p) * st.lastP ^ st.rem) := by ring
          _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * (st.lastP + 1) ^ st.rem) :=
              Nat.mul_le_mul_left _ h_unif
          _ = prodPow N Stail * (st.lastP + 1) ^ st.rem * (∏ p ∈ Stail, (p - 1)) := by ring
      exact Nat.le_of_mul_le_mul_right h1 h_pred_S_pos
    have hpow_pos : 0 < st.lastP ^ st.rem := Nat.pow_pos (by omega)
    exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 hpow_pos htail hbound
  | mod8Exp idx =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [Bool.and_eq_true] at hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      exact checkMod8Invalid_sound h_qpn hx_v.1 hcheck.2 (hx_v.2.2 hcheck.1)
  | mod3Exp idx =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [nat_add_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      have hfeq := hx_v.2.2 hcheck.1
      have hprime := Nat.prime_of_mem_primeFactors hx_v.1
      rcases hcheck.2 with ⟨hp3, he3⟩ | hsig3
      · exact qpn_exp_mod3_rule h_qpn h3 hx_v.1 hp3 (by rw [hfeq]; exact he3)
      · obtain ⟨j, hj⟩ := qpn_factorization_even h_qpn x.p
        have hexact : ExactValuation x.p (2 * j) N := by
          rw [← hj]; exact qpn_exact_val h_qpn hx_v.1
        have hbad : sigma (x.p ^ (2 * j)) % 3 = 0 := by
          rw [← hj, hfeq, ← sigmaPP_eq_sigma hprime]; exact hsig3
        exact rust_sieve_soundness_mod_3 h_qpn (Nat.mod_eq_zero_of_dvd h3) hprime hbad hexact
  | minExpMod idx =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at hcheck
      obtain ⟨⟨hfix, hlt4⟩, hcond⟩ := hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      have hfeq := hx_v.2.2 hfix
      have hge4 : 4 ≤ N.factorization x.p :=
        qpn_exp_ge_four_of_mod h_qpn h3 hx_v.1 (by rcases hcond with (h | h) | h <;> tauto)
      omega
  | cattaneoPrime idx q =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcheck
      obtain ⟨⟨⟨⟨hfix, hqp⟩, hq2⟩, hqmod⟩, hdvd⟩ := hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      have hfeq := hx_v.2.2 hfix
      have hprime := Nat.prime_of_mem_primeFactors hx_v.1
      have hq_prime := prime_of_isPrimeBool hqp
      have hq_odd : q ≠ 2 := by intro h; simp [h] at hq2
      have hk_even : 2 ∣ x.e := by rw [← hfeq]; exact qpn_factorization_even h_qpn x.p
      have h_sig_dvd : q ∣ sigma (x.p ^ x.e) := by
        rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hdvd
      exact qpn_exp_ne_of_cattaneo h_qpn hx_v.1 hk_even hq_prime hq_odd hqmod h_sig_dvd hfeq
  | coprime idx q =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
      obtain ⟨⟨hfix, hhasq⟩, hdvd⟩ := hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      have hfeq := hx_v.2.2 hfix
      have hprime := Nat.prime_of_mem_primeFactors hx_v.1
      have hq_mem := hasPrime_sound hs.entries_valid hhasq
      have hk_even : 2 ∣ x.e := by rw [← hfeq]; exact qpn_factorization_even h_qpn x.p
      have h_sig_dvd : q ∣ sigma (x.p ^ x.e) := by
        rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hdvd
      exact qpn_exp_ne_of_coprime h_qpn hx_v.1 hq_mem hk_even h_sig_dvd hfeq
  | touchardMod24 =>
    unfold checkLeaf at hcheck
    simp only [cond_eq_ite] at hcheck
    have ht24 := qpn_sigma_mod_24 h_qpn
    by_cases hfull : (Nat.beq st.rem 0 && allFixed st.entries) = true
    · simp only [hfull, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff] at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq] at hfull
      obtain ⟨hrem0, hfix⟩ := hfull
      have hsub := validEntries_subset hs.entries_valid
      have hdiff_emp : N.primeFactors \ (st.entries.map Entry.p).toFinset = ∅ :=
        Finset.card_eq_zero.mp (by rw [hs.rem_eq, hrem0])
      have hsig_eq : sigma N = prodSigma N (st.entries.map Entry.p).toFinset := by
        have hs' := sigma_split h_qpn.1.ne' hsub
        rw [hdiff_emp] at hs'
        simpa [prodSigma] using hs'
      have hmod_eq : sigma N % 24 = sigmaModList 24 st.entries := by
        rw [hsig_eq]; exact sigmaModList_sound hs.entries_valid hfix
      rw [hmod_eq] at ht24
      rcases ht24 with h3' | h19'
      · exact hcheck.1 h3'
      · exact hcheck.2 h19'
    · simp only [hfull] at hcheck
      have hFsub := fixedPrimeSet_subset hs.entries_valid
      have hsig_sp := sigma_split h_qpn.1.ne' hFsub
      have hFmod := fixedSigmaMod_sound (m := 24) hs.entries_valid
      set r := prodSigma N (N.primeFactors \ fixedPrimeSet st.entries) % 24
      have hr_lt : r < 24 := Nat.mod_lt _ (by decide)
      have hbad := checkTouchardResidues_sound 24 hcheck r hr_lt
      have hsig_mod : sigma N % 24 = (fixedSigmaMod 24 st.entries * r) % 24 := by
        rw [hsig_sp, Nat.mul_mod, hFmod]
      rw [hsig_mod] at ht24
      rcases ht24 with h3' | h19'
      · exact hbad.1 h3'
      · exact hbad.2 h19'
  | oddSpecialFactors =>
    unfold checkLeaf at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨⟨hrem0, hfix4⟩, heven⟩ := hcheck
    have hsub := validEntries_subset hs.entries_valid
    have hdiff_emp : N.primeFactors \ (st.entries.map Entry.p).toFinset = ∅ :=
      Finset.card_eq_zero.mp (by rw [hs.rem_eq, hrem0])
    have hpf_eq : N.primeFactors = (st.entries.map Entry.p).toFinset := by
      ext q
      constructor
      · intro hq
        by_contra hnot
        have : q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset := Finset.mem_sdiff.mpr ⟨hq, hnot⟩
        rw [hdiff_emp] at this; exact Finset.notMem_empty q this
      · intro hq; exact hsub hq
    have hcount := specialFactorCount_sound hs.entries_valid hfix4
    have hodd := qpn_odd_special_factors h_qpn
    unfold specialFactors at hodd
    rw [hpf_eq, hcount] at hodd
    rcases hodd with ⟨k, hk⟩
    omega
  | eulerCeiling =>
    unfold checkLeaf at hcheck
    have hsub := validEntries_subset hs.entries_valid
    obtain ⟨heN, heD⟩ := eNumOf_eDenOf_eq hs.entries_valid
    rw [heN, heD] at hcheck
    exact isEulerCeilingExceeded_contra h_qpn h3 hsub hcheck

private lemma checkBranchesFuel_sound {N T : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (checkChild : Div3Cert → PartitionState → Bool)
    (ps : List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert))
    (st : PartitionState)
    (hrec : ∀ child st', checkChild child st' = true → ValidState N st' → False)
    (hbl : checkBranchesFuel checkChild ps st T = true)
    (hs : ValidState N st)
    (p : ℕ) (hp_mem : p ∈ N.primeFactors) (hp_gt : st.lastP < p)
    (hp_min : ∀ q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset, p ≤ q)
    (hmem : p ∈ ps.map (fun t => t.1)) :
    False := by
  induction ps with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨p', eInit, wits, child⟩
    unfold checkBranchesFuel at hbl
    simp only [nat_sub_eq, nat_div_eq, nat_mod_eq,
      Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hbl
    obtain ⟨⟨⟨⟨⟨⟨hlt1, hlt2⟩, he2⟩, hge_min⟩, hrange⟩, hchild⟩, hrest⟩ := hbl
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_rest
    · have ⟨h2min, hmin_le⟩ := minExpForDiv3_sound h_qpn h3 hp_mem
      have hv_even := qpn_factorization_even h_qpn p
      have he_le : eInit ≤ N.factorization p := by
        by_contra hlt_e
        have hhi : N.factorization p <
            minExpForDiv3 p + 2 * ((eInit - minExpForDiv3 p) / 2) := by
          obtain ⟨a, ha⟩ := h2min
          obtain ⟨b, hb⟩ := hv_even
          omega
        exact checkEvenRange_sound h_qpn h3 hs.entries_valid hp_mem
          ((eInit - minExpForDiv3 p) / 2) (minExpForDiv3 p) h2min hrange
          (N.factorization p) hmin_le hhi hv_even rfl
      have hs' := add_prime_valid hs hp_mem hp_gt hp_min he_le
      exact hrec child _ hchild hs'
    · exact ih hrest hmem_rest

private lemma checkSweepExceptionsFuel_sound {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (checkChild : Div3Cert → PartitionState → Bool)
    (t : BTree (Nat × List (Nat × ExpWitness) × Div3Cert))
    (st : PartitionState)
    (hrec : ∀ child st', checkChild child st' = true → ValidState N st' → False)
    (hex : checkSweepExceptionsFuel checkChild t st = true)
    (hs : ValidState N st)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_gt : st.lastP < p5)
    (hp5_min : ∀ q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset, p5 ≤ q)
    (hm : memBTree p5 t = true) :
    False := by
  induction t with
  | empty => simp [memBTree] at hm
  | node k v l r ihl ihr =>
    rcases v with ⟨eInit, wits, child⟩
    unfold checkSweepExceptionsFuel at hex
    simp only [nat_sub_eq, nat_div_eq, nat_mod_eq,
      Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hex
    obtain ⟨⟨⟨⟨⟨⟨hlt_k, he2⟩, hge_min⟩, hrange⟩, hchild⟩, hl⟩, hr⟩ := hex
    unfold memBTree at hm
    simp only [cond_eq_ite, Nat.beq_eq, Nat.blt_eq] at hm
    split_ifs at hm with heq hlt
    · subst heq
      have ⟨h2min, hmin_le⟩ := minExpForDiv3_sound h_qpn h3 hp5_mem
      have hv_even := qpn_factorization_even h_qpn p5
      have he_le : eInit ≤ N.factorization p5 := by
        by_contra hlt_e
        have hhi : N.factorization p5 <
            minExpForDiv3 p5 + 2 * ((eInit - minExpForDiv3 p5) / 2) := by
          obtain ⟨a, ha⟩ := h2min
          obtain ⟨b, hb⟩ := hv_even
          omega
        exact checkEvenRange_sound h_qpn h3 hs.entries_valid hp5_mem
          ((eInit - minExpForDiv3 p5) / 2) (minExpForDiv3 p5) h2min hrange
          (N.factorization p5) hmin_le hhi hv_even rfl
      have hs' := add_prime_valid hs hp5_mem hp5_gt hp5_min he_le
      exact hrec child _ hchild hs'
    · exact ihl hl hm
    · exact ihr hr hm

private lemma checkNodeFuel_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (fuel : ℕ) (tree : Div3Cert) (st : PartitionState)
    (hcheck : checkNodeFuel fuel tree st = true) (hs : ValidState N st) :
    False := by
  induction fuel generalizing tree st with
  | zero => simp [checkNodeFuel] at hcheck
  | succ fuel ih =>
    match tree with
    | .leaf reason =>
      exact checkLeaf_sound h_qpn h3 hs hcheck
    | .shardRef _ =>
      simp [checkNodeFuel] at hcheck
    | .assumeNotFermatHighExp =>
      simp [checkNodeFuel] at hcheck
    | .splitExp idx eNext wits cEq cGe =>
      unfold checkNodeFuel at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
      cases hget : st.entries[idx]? with
      | none => rw [hget] at hcheck; cases hcheck
      | some x =>
        rw [hget] at hcheck
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcheck
        obtain ⟨⟨⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩, hEq⟩, hGe⟩ := hcheck
        have hx_mem : x ∈ st.entries := List.mem_of_getElem? hget
        have hx_v := hs.entries_valid.2 x hx_mem
        have hv_even := qpn_factorization_even h_qpn x.p
        by_cases hveq : N.factorization x.p = x.e
        · obtain ⟨hv', hmap', hmem'⟩ := updateEntry_valid hs.entries_valid hget hx_v.2.1 (fun _ => hveq)
          have hs' : ValidState N { st with entries := updateEntry idx x.e true st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cEq _ hEq hs'
        · have hge_next : eNext ≤ N.factorization x.p := by
            by_contra hlt_next
            have hlo : x.e + 2 ≤ N.factorization x.p := by
              obtain ⟨a, ha⟩ := hv_even
              omega
            have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
            exact checkEvenRange_sound h_qpn h3 hs.entries_valid hx_v.1
              ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
              (N.factorization x.p) hlo hhi hv_even rfl
          obtain ⟨hv', hmap', hmem'⟩ := @updateEntry_valid N idx eNext false st.entries x
            hs.entries_valid hget hge_next (fun h => by cases h)
          have hs' : ValidState N { st with entries := updateEntry idx eNext false st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cGe _ hGe hs'
    | .branchNext ps T cTail =>
      unfold checkNodeFuel at hcheck
      simp only [nat_add_eq, nat_sub_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨hrem1, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
      set Tpref := (st.entries.map Entry.p).toFinset
      set Stail := N.primeFactors \ Tpref
      have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_eq]; omega)
      set pMin := Stail.min' hne
      have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
      have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
      have hpMin_gt : st.lastP < pMin := validState_tail_gt hs hpMin_in
      have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
      by_cases hpT : pMin < T
      · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
        have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
          checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
        exact checkBranchesFuel_sound h_qpn h3 (checkNodeFuel fuel) ps st ih
          hbl hs pMin hpMin_mem hpMin_gt hpMin_min hmem_map
      · have hs' : ValidState N { st with lastP := T - 1 } :=
          ⟨hs.entries_valid,
           fun x hx => by dsimp only; have := hs.entries_le_last x hx; omega,
           fun q hq => by
             rcases hs.all_covered q hq with hm | _
             · left; exact hm
             · by_cases hqm : q ∈ Tpref
               · left; exact hqm
               · right
                 dsimp only
                 have hqle := hpMin_min q (Finset.mem_sdiff.mpr ⟨hq, hqm⟩)
                 omega,
           hs.rem_eq⟩
        exact ih cTail _ htail hs'
    | .lastPrimeRange lo hi wits =>
      exact checkLastPrimeRange_sound h_qpn h3 hs hcheck
    | .twoPrimeSweep ln ld un ud lo hi depth exceptions =>
      unfold checkNodeFuel at hcheck
      simp only [Bool.and_eq_true] at hcheck
      obtain ⟨hhdr, hexcs⟩ := hcheck
      obtain ⟨p5, hp5_mem, hp5_gt, hp5_min, hmem_bt⟩ :=
        checkTwoPrimeSweepHeader_sound h_qpn h3 hs hhdr
      exact checkSweepExceptionsFuel_sound h_qpn h3 (checkNodeFuel fuel) exceptions st ih
        hexcs hs p5 hp5_mem hp5_gt hp5_min hmem_bt
    | .multilinearResolve lifts =>
      simp only [checkNodeFuel] at hcheck
      cases hml : applyMultilinearLifts lifts st.entries with
      | none => rw [hml] at hcheck; cases hcheck
      | some es' =>
        rw [hml] at hcheck
        simp only at hcheck
        have hs' := applyMultilinearLifts_valid h_qpn h3 lifts hml hs
        obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
        have hsub := validEntries_subset hs'.entries_valid
        have hlo := (validEntries_bounds hs'.entries_valid).2.2.2.1
        have hpMin := validEntries_lDen_le_N h_qpn hs'.entries_valid
        exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap

/-- Structural soundness of the monolithic checker `checkNode` for any valid `PartitionState`. -/
theorem checkNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (tree : Div3Cert) (st : PartitionState)
    (hcheck : checkNode tree st = true) (hs : ValidState N st) :
    False :=
  checkNodeFuel_sound h_qpn h3 64 tree st hcheck hs

private lemma checkSkeletonNodeFuel_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (fuel : ℕ) (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) (shards : String → Option Div3Cert)
    (hcheck : checkSkeletonNodeFuel fuel tree st specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedState = true)
    (hs : ValidState N st) :
    False := by
  induction fuel generalizing tree st with
  | zero => simp [checkSkeletonNodeFuel] at hcheck
  | succ fuel ih =>
    match tree with
    | .leaf reason =>
      exact checkLeaf_sound h_qpn h3 hs hcheck
    | .shardRef shardId =>
      simp only [checkSkeletonNodeFuel] at hcheck
      cases hfind : findShardSpec specs shardId with
      | none => rw [hfind] at hcheck; cases hcheck
      | some spec =>
        rw [hfind] at hcheck
        have hmem : spec ∈ specs := List.mem_of_find?_eq_some hfind
        have hst_eq : spec.expectedState = st := beqState_eq hcheck
        obtain ⟨shardTree, _, hshard_ok⟩ := hshards spec hmem
        rw [hst_eq] at hshard_ok
        exact checkNode_sound h_qpn h3 shardTree st hshard_ok hs
    | .assumeNotFermatHighExp =>
      simp [checkSkeletonNodeFuel] at hcheck
    | .splitExp idx eNext wits cEq cGe =>
      unfold checkSkeletonNodeFuel at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
      cases hget : st.entries[idx]? with
      | none => rw [hget] at hcheck; cases hcheck
      | some x =>
        rw [hget] at hcheck
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcheck
        obtain ⟨⟨⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩, hEq⟩, hGe⟩ := hcheck
        have hx_mem : x ∈ st.entries := List.mem_of_getElem? hget
        have hx_v := hs.entries_valid.2 x hx_mem
        have hv_even := qpn_factorization_even h_qpn x.p
        by_cases hveq : N.factorization x.p = x.e
        · obtain ⟨hv', hmap', hmem'⟩ := updateEntry_valid hs.entries_valid hget hx_v.2.1 (fun _ => hveq)
          have hs' : ValidState N { st with entries := updateEntry idx x.e true st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cEq _ hEq hs'
        · have hge_next : eNext ≤ N.factorization x.p := by
            by_contra hlt_next
            have hlo : x.e + 2 ≤ N.factorization x.p := by
              obtain ⟨a, ha⟩ := hv_even
              omega
            have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
            exact checkEvenRange_sound h_qpn h3 hs.entries_valid hx_v.1
              ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
              (N.factorization x.p) hlo hhi hv_even rfl
          obtain ⟨hv', hmap', hmem'⟩ := @updateEntry_valid N idx eNext false st.entries x
            hs.entries_valid hget hge_next (fun h => by cases h)
          have hs' : ValidState N { st with entries := updateEntry idx eNext false st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cGe _ hGe hs'
    | .branchNext ps T cTail =>
      unfold checkSkeletonNodeFuel at hcheck
      simp only [nat_add_eq, nat_sub_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨hrem1, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
      set Tpref := (st.entries.map Entry.p).toFinset
      set Stail := N.primeFactors \ Tpref
      have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_eq]; omega)
      set pMin := Stail.min' hne
      have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
      have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
      have hpMin_gt : st.lastP < pMin := validState_tail_gt hs hpMin_in
      have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
      by_cases hpT : pMin < T
      · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
        have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
          checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
        exact checkBranchesFuel_sound h_qpn h3 (fun c s => checkSkeletonNodeFuel fuel c s specs) ps st ih
          hbl hs pMin hpMin_mem hpMin_gt hpMin_min hmem_map
      · have hs' : ValidState N { st with lastP := T - 1 } :=
          ⟨hs.entries_valid,
           fun x hx => by dsimp only; have := hs.entries_le_last x hx; omega,
           fun q hq => by
             rcases hs.all_covered q hq with hm | _
             · left; exact hm
             · by_cases hqm : q ∈ Tpref
               · left; exact hqm
               · right
                 dsimp only
                 have hqle := hpMin_min q (Finset.mem_sdiff.mpr ⟨hq, hqm⟩)
                 omega,
           hs.rem_eq⟩
        exact ih cTail _ htail hs'
    | .lastPrimeRange lo hi wits =>
      exact checkLastPrimeRange_sound h_qpn h3 hs hcheck
    | .twoPrimeSweep ln ld un ud lo hi depth exceptions =>
      unfold checkSkeletonNodeFuel at hcheck
      simp only [Bool.and_eq_true] at hcheck
      obtain ⟨hhdr, hexcs⟩ := hcheck
      obtain ⟨p5, hp5_mem, hp5_gt, hp5_min, hmem_bt⟩ :=
        checkTwoPrimeSweepHeader_sound h_qpn h3 hs hhdr
      exact checkSweepExceptionsFuel_sound h_qpn h3 (fun c s => checkSkeletonNodeFuel fuel c s specs)
        exceptions st ih hexcs hs p5 hp5_mem hp5_gt hp5_min hmem_bt
    | .multilinearResolve lifts =>
      simp only [checkSkeletonNodeFuel] at hcheck
      cases hml : applyMultilinearLifts lifts st.entries with
      | none => rw [hml] at hcheck; cases hcheck
      | some es' =>
        rw [hml] at hcheck
        simp only at hcheck
        have hs' := applyMultilinearLifts_valid h_qpn h3 lifts hml hs
        obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
        have hsub := validEntries_subset hs'.entries_valid
        have hlo := (validEntries_bounds hs'.entries_valid).2.2.2.1
        have hpMin := validEntries_lDen_le_N h_qpn hs'.entries_valid
        exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap

/-- Structural soundness of `checkSkeletonNode` given verified shard trees for all `specs`. -/
@[ualbf_core_theorem]
theorem checkSkeletonNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) (shards : String → Option Div3Cert)
    (hcheck : checkSkeletonNode tree st specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedState = true)
    (hs : ValidState N st) :
    False :=
  checkSkeletonNodeFuel_sound h_qpn h3 64 tree st specs shards hcheck hshards hs

/-- Every quasiperfect number `N` with `3 ∣ N` and `ω(N) = 7` satisfies `ValidState N PartitionState.root`
    (with `3^4 ∣ N` by `val_3_ge_4` and `6` remaining prime factors strictly greater than `3`). -/
lemma root_validState {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hcard7 : N.primeFactors.card = 7) :
    ValidState N PartitionState.root := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h3_ge4 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  refine ⟨⟨by simp [PartitionState.root], ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [PartitionState.root, List.mem_singleton] at hx
    subst hx
    exact ⟨h3_mem, h3_ge4, fun h => by cases h⟩
  · intro x hx
    simp only [PartitionState.root, List.mem_singleton] at hx
    subst hx; exact le_rfl
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd := qpn_prime_odd h_qpn hp
    by_cases hp3 : p = 3
    · left; simp [PartitionState.root, hp3]
    · right; dsimp only [PartitionState.root]; have := hp_prime.two_le; omega
  · have hset : (PartitionState.root.entries.map Entry.p).toFinset = {3} := by
      simp [PartitionState.root]
    rw [hset, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h3_mem, hcard7]
    rfl

/-- Top-level soundness theorem for sharded 7-prime refutation trees:
    if `checkDiv3Omega8 root specs shards = true`, then no quasiperfect number `N`
    with `3 ∣ N` and `N.primeFactors.card = 7` exists. -/
@[ualbf_core_theorem]
theorem checkDiv3Omega8_sound (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert)
    (hcheck : checkDiv3Omega8 root specs shards = true) :
    ∀ N, IsQuasiperfect N → 3 ∣ N → N.primeFactors.card ≠ 7 := by
  unfold checkDiv3Omega8 at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true] at hcheck
  rcases hcheck with ⟨hskel, hspecs⟩
  have hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedState = true := by
    intro spec hmem
    have hsp := hspecs spec hmem
    cases hlookup : shards spec.shardId with
    | none => rw [hlookup] at hsp; simp at hsp
    | some st => rw [hlookup] at hsp; exact ⟨st, rfl, hsp⟩
  intro N h_qpn h3 hcard7
  exact checkSkeletonNode_sound h_qpn h3 root PartitionState.root specs shards hskel hshards
    (root_validState h_qpn h3 hcard7)

/-- Monolithic soundness corollary: if `checkNode root PartitionState.root = true`,
    then no quasiperfect number `N` with `3 ∣ N` and `N.primeFactors.card = 7` exists. -/
theorem checkNode_root_sound (root : Div3Cert)
    (hcheck : checkNode root PartitionState.root = true) :
    ∀ N, IsQuasiperfect N → 3 ∣ N → N.primeFactors.card ≠ 7 := by
  intro N h_qpn h3 hcard7
  exact checkNode_sound h_qpn h3 root PartitionState.root hcheck
    (root_validState h_qpn h3 hcard7)

/-! ### Part 6b: Isolated Conditional Fermat-Stem High-Exponent Wrapper -/

/-- Exact residual high-exponent Fermat-stem predicate for `3 ∣ N ∧ ω(N) = 7`:
    captures the unclosed high-exponent `{3, 5}` near-2 Euler-gap tail:
    - `N.primeFactors.card = 7`, `3 ∈ N.primeFactors`, `5 ∈ N.primeFactors`,
      `12 ≤ N.factorization 3`, `16 ≤ N.factorization 5`, and either:
      1. Canonical 5-prime Fermat stem `{3, 5, 17, 257, 65537} ⊆ N.primeFactors` with
         `8 ≤ N.factorization 17`, `16 ≤ N.factorization 257`, `10 ≤ N.factorization 65537`,
         and sixth prime factor `p₆` satisfying `65537 < p₆ < 2 ^ 33` (which tightens to
         `2 ^ 32 < p₆ < 2 ^ 33` above the abundancy floor), or
      2. Canonical 4-prime Fermat stem `{3, 5, 17, 257} ⊆ N.primeFactors` with
         `8 ≤ N.factorization 17`, `16 ≤ N.factorization 257`, or
      3. A 5-prime `{3, 5}` prefix `T ⊆ N.primeFactors` (`T.card = 5`, `3 ∈ T`, `5 ∈ T`)
         with near-2 Euler product `0 < 2 - ∏ p ∈ T, p / (p - 1) ≤ 4 / 50000`. -/
def FermatStemHighExp (N : ℕ) : Prop :=
  N.primeFactors.card = 7 ∧
  3 ∈ N.primeFactors ∧ 5 ∈ N.primeFactors ∧
  ((12 ≤ N.factorization 3 ∧ 16 ≤ N.factorization 5 ∧
      17 ∈ N.primeFactors ∧ 257 ∈ N.primeFactors ∧ 65537 ∈ N.primeFactors ∧
      8 ≤ N.factorization 17 ∧ 16 ≤ N.factorization 257 ∧ 10 ≤ N.factorization 65537) ∨
   (∃ T : Finset ℕ, T ⊆ N.primeFactors ∧ T.card = 4 ∧ 3 ∈ T ∧ 5 ∈ T ∧
      ((prodSigma N T : ℚ) / (prodPow N T : ℚ)) < 2 ∧
      (2 - (prodSigma N T : ℚ) / (prodPow N T : ℚ)) * 100 ≤ 1) ∨
   (∃ T : Finset ℕ, T ⊆ N.primeFactors ∧ T.card = 5 ∧ 3 ∈ T ∧ 5 ∈ T ∧
      ((prodSigma N T : ℚ) / (prodPow N T : ℚ)) < 2 ∧
      (2 - (prodSigma N T : ℚ) / (prodPow N T : ℚ)) * 50000 ≤ 4))

lemma checkFermatHighExpState_sound {N : ℕ}
    {st : PartitionState} (hs : ValidState N st)
    (hcheck : checkFermatHighExpState st = true) :
    FermatStemHighExp N := by
  unfold checkFermatHighExpState at hcheck
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq,
    Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hcheck
  obtain ⟨hcard7_eq, hcases⟩ := hcheck
  set T := (st.entries.map Entry.p).toFinset
  have hsub := validEntries_subset hs.entries_valid
  have hTcard : T.card = st.entries.length := by
    rw [List.toFinset_card_of_nodup hs.entries_valid.1, List.length_map]
  have hNcard : N.primeFactors.card = 7 := by
    have hsplit : (N.primeFactors \ T).card + T.card = N.primeFactors.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hrem : (N.primeFactors \ T).card = st.rem := hs.rem_eq
    omega
  have hmem_of_hp : ∀ q, hasPrime q st.entries = true → q ∈ T := by
    intro q hq
    suffices ∀ es : List Entry, hasPrime q es = true → q ∈ (es.map Entry.p).toFinset from this st.entries hq
    intro es
    induction es with
    | nil => simp [hasPrime]
    | cons a as ih =>
      unfold hasPrime
      simp only [cond_eq_ite, Nat.beq_eq]
      split_ifs with ha
      · intro _; subst ha; simp [List.toFinset_cons]
      · intro h; simp [List.toFinset_cons, ih h]
  rcases hcases with (⟨⟨⟨⟨⟨_hrem2, _hlast⟩, ⟨h3e, h5e⟩⟩, h17e⟩, h257e⟩, h65537e⟩ |
    ⟨⟨⟨⟨⟨hrem3, h3p⟩, h5p⟩, huN_lt⟩, hlN_lt⟩, hgap⟩) |
    ⟨⟨⟨⟨⟨hrem2, h3p⟩, h5p⟩, huN_lt⟩, hlN_lt⟩, hgap⟩
  · obtain ⟨h3m, _, h3v⟩ := hasEntryGe_sound hs.entries_valid h3e
    obtain ⟨h5m, _, h5v⟩ := hasEntryGe_sound hs.entries_valid h5e
    obtain ⟨h17m, _, h17v⟩ := hasEntryGe_sound hs.entries_valid h17e
    obtain ⟨h257m, _, h257v⟩ := hasEntryGe_sound hs.entries_valid h257e
    obtain ⟨h65537m, _, h65537v⟩ := hasEntryGe_sound hs.entries_valid h65537e
    exact ⟨hNcard, h3m, h5m, Or.inl ⟨h3v, h5v, h17m, h257m, h65537m, h17v, h257v, h65537v⟩⟩
  · have h3T : 3 ∈ T := hmem_of_hp 3 h3p
    have h5T : 5 ∈ T := hmem_of_hp 5 h5p
    have h3m : 3 ∈ N.primeFactors := hsub h3T
    have h5m : 5 ∈ N.primeFactors := hsub h5T
    obtain ⟨hlD_pos, huD_pos, hP_le, hlo, hhi⟩ := validEntries_bounds hs.entries_valid
    have hlD_q : (0 : ℚ) < (lDenOf st.entries : ℚ) := Nat.cast_pos.mpr hlD_pos
    have huD_q : (0 : ℚ) < (uDenOf st.entries : ℚ) := Nat.cast_pos.mpr huD_pos
    have hP_q : (0 : ℚ) < (prodPow N T : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hlD_pos hP_le)
    have hlt2 : (prodSigma N T : ℚ) / (prodPow N T : ℚ) < 2 := by
      have h1 : (prodSigma N T : ℚ) / (prodPow N T : ℚ) ≤ (uNumOf st.entries : ℚ) / (uDenOf st.entries : ℚ) := by
        rw [div_le_div_iff₀ hP_q huD_q]
        have hhi' : prodSigma N T * uDenOf st.entries ≤ uNumOf st.entries * prodPow N T := by
          rw [mul_comm (uNumOf st.entries)]; exact hhi
        exact_mod_cast hhi'
      have h2 : (uNumOf st.entries : ℚ) / (uDenOf st.entries : ℚ) < 2 := by
        rw [div_lt_iff₀ huD_q]
        have hq : ((uNumOf st.entries : ℕ) : ℚ) < ((2 * uDenOf st.entries : ℕ) : ℚ) :=
          Nat.cast_lt.mpr huN_lt
        rw [Nat.cast_mul, Nat.cast_ofNat] at hq
        linarith
      linarith
    have hlo_q : (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ) ≤
        (prodSigma N T : ℚ) / (prodPow N T : ℚ) := by
      rw [div_le_div_iff₀ hlD_q hP_q]
      have hlo' : lNumOf st.entries * prodPow N T ≤ prodSigma N T * lDenOf st.entries := by
        rw [mul_comm (prodSigma N T)]; exact hlo
      exact_mod_cast hlo'
    have hgap_l : (2 - (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ)) * 100 ≤ 1 := by
      have h1 : (2 - (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ)) * 100 =
          ((2 * (lDenOf st.entries : ℚ) - (lNumOf st.entries : ℚ)) * 100) /
            (lDenOf st.entries : ℚ) := by
        field_simp [ne_of_gt hlD_q]
      rw [h1, div_le_iff₀ hlD_q]
      have hq : (((2 * lDenOf st.entries - lNumOf st.entries) * 100 : ℕ) : ℚ) ≤
          (lDenOf st.entries : ℚ) := Nat.cast_le.mpr hgap
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlN_lt), Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_ofNat] at hq
      linarith
    have hgap_q : (2 - (prodSigma N T : ℚ) / (prodPow N T : ℚ)) * 100 ≤ 1 := by linarith
    have hTcard4 : T.card = 4 := by omega
    exact ⟨hNcard, h3m, h5m, Or.inr (Or.inl ⟨T, hsub, hTcard4, h3T, h5T, hlt2, hgap_q⟩)⟩
  · have h3T : 3 ∈ T := hmem_of_hp 3 h3p
    have h5T : 5 ∈ T := hmem_of_hp 5 h5p
    have h3m : 3 ∈ N.primeFactors := hsub h3T
    have h5m : 5 ∈ N.primeFactors := hsub h5T
    obtain ⟨hlD_pos, huD_pos, hP_le, hlo, hhi⟩ := validEntries_bounds hs.entries_valid
    have hlD_q : (0 : ℚ) < (lDenOf st.entries : ℚ) := Nat.cast_pos.mpr hlD_pos
    have huD_q : (0 : ℚ) < (uDenOf st.entries : ℚ) := Nat.cast_pos.mpr huD_pos
    have hP_q : (0 : ℚ) < (prodPow N T : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hlD_pos hP_le)
    have hlt2 : (prodSigma N T : ℚ) / (prodPow N T : ℚ) < 2 := by
      have h1 : (prodSigma N T : ℚ) / (prodPow N T : ℚ) ≤ (uNumOf st.entries : ℚ) / (uDenOf st.entries : ℚ) := by
        rw [div_le_div_iff₀ hP_q huD_q]
        have hhi' : prodSigma N T * uDenOf st.entries ≤ uNumOf st.entries * prodPow N T := by
          rw [mul_comm (uNumOf st.entries)]; exact hhi
        exact_mod_cast hhi'
      have h2 : (uNumOf st.entries : ℚ) / (uDenOf st.entries : ℚ) < 2 := by
        rw [div_lt_iff₀ huD_q]
        have hq : ((uNumOf st.entries : ℕ) : ℚ) < ((2 * uDenOf st.entries : ℕ) : ℚ) :=
          Nat.cast_lt.mpr huN_lt
        rw [Nat.cast_mul, Nat.cast_ofNat] at hq
        linarith
      linarith
    have hlo_q : (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ) ≤
        (prodSigma N T : ℚ) / (prodPow N T : ℚ) := by
      rw [div_le_div_iff₀ hlD_q hP_q]
      have hlo' : lNumOf st.entries * prodPow N T ≤ prodSigma N T * lDenOf st.entries := by
        rw [mul_comm (prodSigma N T)]; exact hlo
      exact_mod_cast hlo'
    have hgap_l : (2 - (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ)) * 50000 ≤ 4 := by
      have h1 : (2 - (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ)) * 50000 =
          ((2 * (lDenOf st.entries : ℚ) - (lNumOf st.entries : ℚ)) * 50000) /
            (lDenOf st.entries : ℚ) := by
        field_simp [ne_of_gt hlD_q]
      rw [h1, div_le_iff₀ hlD_q]
      have hq : (((2 * lDenOf st.entries - lNumOf st.entries) * 50000 : ℕ) : ℚ) ≤
          ((4 * lDenOf st.entries : ℕ) : ℚ) := Nat.cast_le.mpr hgap
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlN_lt), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hq
      linarith
    have hgap_q : (2 - (prodSigma N T : ℚ) / (prodPow N T : ℚ)) * 50000 ≤ 4 := by
      linarith
    have hTcard5 : T.card = 5 := by omega
    exact ⟨hNcard, h3m, h5m,
      Or.inr (Or.inr ⟨T, hsub, hTcard5, h3T, h5T, hlt2, hgap_q⟩)⟩

private lemma checkConditionalNodeFuel_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hnot : ¬ FermatStemHighExp N)
    (fuel : ℕ) (tree : Div3Cert) (st : PartitionState)
    (hcheck : checkConditionalNodeFuel fuel tree st = true) (hs : ValidState N st) :
    False := by
  induction fuel generalizing tree st with
  | zero => simp [checkConditionalNodeFuel] at hcheck
  | succ fuel ih =>
    match tree with
    | .leaf reason =>
      exact checkLeaf_sound h_qpn h3 hs hcheck
    | .shardRef _ =>
      simp [checkConditionalNodeFuel] at hcheck
    | .assumeNotFermatHighExp =>
      exact hnot (checkFermatHighExpState_sound hs hcheck)
    | .splitExp idx eNext wits cEq cGe =>
      unfold checkConditionalNodeFuel at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
      cases hget : st.entries[idx]? with
      | none => rw [hget] at hcheck; cases hcheck
      | some x =>
        rw [hget] at hcheck
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcheck
        obtain ⟨⟨⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩, hEq⟩, hGe⟩ := hcheck
        have hx_mem : x ∈ st.entries := List.mem_of_getElem? hget
        have hx_v := hs.entries_valid.2 x hx_mem
        have hv_even := qpn_factorization_even h_qpn x.p
        by_cases hveq : N.factorization x.p = x.e
        · obtain ⟨hv', hmap', hmem'⟩ := updateEntry_valid hs.entries_valid hget hx_v.2.1 (fun _ => hveq)
          have hs' : ValidState N { st with entries := updateEntry idx x.e true st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cEq _ hEq hs'
        · have hge_next : eNext ≤ N.factorization x.p := by
            by_contra hlt_next
            have hlo : x.e + 2 ≤ N.factorization x.p := by
              obtain ⟨a, ha⟩ := hv_even
              omega
            have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
            exact checkEvenRange_sound h_qpn h3 hs.entries_valid hx_v.1
              ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
              (N.factorization x.p) hlo hhi hv_even rfl
          obtain ⟨hv', hmap', hmem'⟩ := @updateEntry_valid N idx eNext false st.entries x
            hs.entries_valid hget hge_next (fun h => by cases h)
          have hs' : ValidState N { st with entries := updateEntry idx eNext false st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cGe _ hGe hs'
    | .branchNext ps T cTail =>
      unfold checkConditionalNodeFuel at hcheck
      simp only [nat_add_eq, nat_sub_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨hrem1, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
      set Tpref := (st.entries.map Entry.p).toFinset
      set Stail := N.primeFactors \ Tpref
      have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_eq]; omega)
      set pMin := Stail.min' hne
      have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
      have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
      have hpMin_gt : st.lastP < pMin := validState_tail_gt hs hpMin_in
      have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
      by_cases hpT : pMin < T
      · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
        have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
          checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
        exact checkBranchesFuel_sound h_qpn h3 (checkConditionalNodeFuel fuel) ps st ih
          hbl hs pMin hpMin_mem hpMin_gt hpMin_min hmem_map
      · have hs' : ValidState N { st with lastP := T - 1 } :=
          ⟨hs.entries_valid,
           fun x hx => by dsimp only; have := hs.entries_le_last x hx; omega,
           fun q hq => by
             rcases hs.all_covered q hq with hm | _
             · left; exact hm
             · by_cases hqm : q ∈ Tpref
               · left; exact hqm
               · right
                 dsimp only
                 have hqle := hpMin_min q (Finset.mem_sdiff.mpr ⟨hq, hqm⟩)
                 omega,
           hs.rem_eq⟩
        exact ih cTail _ htail hs'
    | .lastPrimeRange lo hi wits =>
      exact checkLastPrimeRange_sound h_qpn h3 hs hcheck
    | .twoPrimeSweep ln ld un ud lo hi depth exceptions =>
      unfold checkConditionalNodeFuel at hcheck
      simp only [Bool.and_eq_true] at hcheck
      obtain ⟨hhdr, hexcs⟩ := hcheck
      obtain ⟨p5, hp5_mem, hp5_gt, hp5_min, hmem_bt⟩ :=
        checkTwoPrimeSweepHeader_sound h_qpn h3 hs hhdr
      exact checkSweepExceptionsFuel_sound h_qpn h3 (checkConditionalNodeFuel fuel)
        exceptions st ih hexcs hs p5 hp5_mem hp5_gt hp5_min hmem_bt
    | .multilinearResolve lifts =>
      simp only [checkConditionalNodeFuel] at hcheck
      cases hml : applyMultilinearLifts lifts st.entries with
      | none => rw [hml] at hcheck; cases hcheck
      | some es' =>
        rw [hml] at hcheck
        simp only at hcheck
        have hs' := applyMultilinearLifts_valid h_qpn h3 lifts hml hs
        obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
        have hsub := validEntries_subset hs'.entries_valid
        have hlo := (validEntries_bounds hs'.entries_valid).2.2.2.1
        have hpMin := validEntries_lDen_le_N h_qpn hs'.entries_valid
        exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap

/-- Structural soundness of `checkConditionalNode` under `¬ FermatStemHighExp N`. -/
theorem checkConditionalNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hnot : ¬ FermatStemHighExp N)
    (tree : Div3Cert) (st : PartitionState)
    (hcheck : checkConditionalNode tree st = true) (hs : ValidState N st) :
    False :=
  checkConditionalNodeFuel_sound h_qpn h3 hnot 64 tree st hcheck hs

private lemma checkConditionalSkeletonNodeFuel_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hnot : ¬ FermatStemHighExp N)
    (fuel : ℕ) (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) (shards : String → Option Div3Cert)
    (hcheck : checkConditionalSkeletonNodeFuel fuel tree st specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkConditionalShardTree shardTree spec.expectedState = true)
    (hs : ValidState N st) :
    False := by
  induction fuel generalizing tree st with
  | zero => simp [checkConditionalSkeletonNodeFuel] at hcheck
  | succ fuel ih =>
    match tree with
    | .leaf reason =>
      exact checkLeaf_sound h_qpn h3 hs hcheck
    | .shardRef shardId =>
      simp only [checkConditionalSkeletonNodeFuel] at hcheck
      cases hfind : findShardSpec specs shardId with
      | none => rw [hfind] at hcheck; cases hcheck
      | some spec =>
        rw [hfind] at hcheck
        have hmem : spec ∈ specs := List.mem_of_find?_eq_some hfind
        have hst_eq : spec.expectedState = st := beqState_eq hcheck
        obtain ⟨shardTree, _, hshard_ok⟩ := hshards spec hmem
        rw [hst_eq] at hshard_ok
        exact checkConditionalNode_sound h_qpn h3 hnot shardTree st hshard_ok hs
    | .assumeNotFermatHighExp =>
      exact hnot (checkFermatHighExpState_sound hs hcheck)
    | .splitExp idx eNext wits cEq cGe =>
      unfold checkConditionalSkeletonNodeFuel at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
      cases hget : st.entries[idx]? with
      | none => rw [hget] at hcheck; cases hcheck
      | some x =>
        rw [hget] at hcheck
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcheck
        obtain ⟨⟨⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩, hEq⟩, hGe⟩ := hcheck
        have hx_mem : x ∈ st.entries := List.mem_of_getElem? hget
        have hx_v := hs.entries_valid.2 x hx_mem
        have hv_even := qpn_factorization_even h_qpn x.p
        by_cases hveq : N.factorization x.p = x.e
        · obtain ⟨hv', hmap', hmem'⟩ := updateEntry_valid hs.entries_valid hget hx_v.2.1 (fun _ => hveq)
          have hs' : ValidState N { st with entries := updateEntry idx x.e true st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cEq _ hEq hs'
        · have hge_next : eNext ≤ N.factorization x.p := by
            by_contra hlt_next
            have hlo : x.e + 2 ≤ N.factorization x.p := by
              obtain ⟨a, ha⟩ := hv_even
              omega
            have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
            exact checkEvenRange_sound h_qpn h3 hs.entries_valid hx_v.1
              ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
              (N.factorization x.p) hlo hhi hv_even rfl
          obtain ⟨hv', hmap', hmem'⟩ := @updateEntry_valid N idx eNext false st.entries x
            hs.entries_valid hget hge_next (fun h => by cases h)
          have hs' : ValidState N { st with entries := updateEntry idx eNext false st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cGe _ hGe hs'
    | .branchNext ps T cTail =>
      unfold checkConditionalSkeletonNodeFuel at hcheck
      simp only [nat_add_eq, nat_sub_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨hrem1, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
      set Tpref := (st.entries.map Entry.p).toFinset
      set Stail := N.primeFactors \ Tpref
      have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_eq]; omega)
      set pMin := Stail.min' hne
      have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
      have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
      have hpMin_gt : st.lastP < pMin := validState_tail_gt hs hpMin_in
      have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
      by_cases hpT : pMin < T
      · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
        have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
          checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
        exact checkBranchesFuel_sound h_qpn h3
          (fun c s => checkConditionalSkeletonNodeFuel fuel c s specs) ps st ih
          hbl hs pMin hpMin_mem hpMin_gt hpMin_min hmem_map
      · have hs' : ValidState N { st with lastP := T - 1 } :=
          ⟨hs.entries_valid,
           fun x hx => by dsimp only; have := hs.entries_le_last x hx; omega,
           fun q hq => by
             rcases hs.all_covered q hq with hm | _
             · left; exact hm
             · by_cases hqm : q ∈ Tpref
               · left; exact hqm
               · right
                 dsimp only
                 have hqle := hpMin_min q (Finset.mem_sdiff.mpr ⟨hq, hqm⟩)
                 omega,
           hs.rem_eq⟩
        exact ih cTail _ htail hs'
    | .lastPrimeRange lo hi wits =>
      exact checkLastPrimeRange_sound h_qpn h3 hs hcheck
    | .twoPrimeSweep ln ld un ud lo hi depth exceptions =>
      unfold checkConditionalSkeletonNodeFuel at hcheck
      simp only [Bool.and_eq_true] at hcheck
      obtain ⟨hhdr, hexcs⟩ := hcheck
      obtain ⟨p5, hp5_mem, hp5_gt, hp5_min, hmem_bt⟩ :=
        checkTwoPrimeSweepHeader_sound h_qpn h3 hs hhdr
      exact checkSweepExceptionsFuel_sound h_qpn h3
        (fun c s => checkConditionalSkeletonNodeFuel fuel c s specs)
        exceptions st ih hexcs hs p5 hp5_mem hp5_gt hp5_min hmem_bt
    | .multilinearResolve lifts =>
      simp only [checkConditionalSkeletonNodeFuel] at hcheck
      cases hml : applyMultilinearLifts lifts st.entries with
      | none => rw [hml] at hcheck; cases hcheck
      | some es' =>
        rw [hml] at hcheck
        simp only at hcheck
        have hs' := applyMultilinearLifts_valid h_qpn h3 lifts hml hs
        obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
        have hsub := validEntries_subset hs'.entries_valid
        have hlo := (validEntries_bounds hs'.entries_valid).2.2.2.1
        have hpMin := validEntries_lDen_le_N h_qpn hs'.entries_valid
        exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap

/-- Structural soundness of `checkConditionalSkeletonNode` under `¬ FermatStemHighExp N`. -/
theorem checkConditionalSkeletonNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hnot : ¬ FermatStemHighExp N)
    (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) (shards : String → Option Div3Cert)
    (hcheck : checkConditionalSkeletonNode tree st specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkConditionalShardTree shardTree spec.expectedState = true)
    (hs : ValidState N st) :
    False :=
  checkConditionalSkeletonNodeFuel_sound h_qpn h3 hnot 64 tree st specs shards hcheck hshards hs

/-- Top-level conditional soundness theorem for sharded 7-prime refutation trees:
    if `checkDiv3Omega8Conditional root specs shards = true`, then no quasiperfect number `N`
    with `3 ∣ N`, `¬ FermatStemHighExp N`, and `N.primeFactors.card = 7` exists.
    Strictly separated from the unconditional `checkDiv3Omega8_sound`. -/
@[ualbf_core_theorem]
theorem checkDiv3Omega8_conditional_sound (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert)
    (hcheck : checkDiv3Omega8Conditional root specs shards = true) :
    ∀ N, IsQuasiperfect N → 3 ∣ N → ¬ FermatStemHighExp N → N.primeFactors.card ≠ 7 := by
  unfold checkDiv3Omega8Conditional at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true] at hcheck
  rcases hcheck with ⟨hskel, hspecs⟩
  have hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkConditionalShardTree shardTree spec.expectedState = true := by
    intro spec hmem
    have hsp := hspecs spec hmem
    cases hlookup : shards spec.shardId with
    | none => rw [hlookup] at hsp; simp at hsp
    | some st => rw [hlookup] at hsp; exact ⟨st, rfl, hsp⟩
  intro N h_qpn h3 hnot hcard7
  exact checkConditionalSkeletonNode_sound h_qpn h3 hnot root PartitionState.root specs shards
    hskel hshards (root_validState h_qpn h3 hcard7)

/-! ### Part 7: Pure-Kernel Self-Tests (Positive & Negative) -/

/-- Positive test: `minExpForDiv3` automatically enforces `v_5 ≥ 6` and `v_7 ≥ 4`. -/
theorem test_minExpForDiv3 :
    minExpForDiv3 5 = 6 ∧ minExpForDiv3 7 = 4 ∧ minExpForDiv3 11 = 4 ∧ minExpForDiv3 17 = 2 := by
  decide

/-- Positive test: `minExpMod` refutes `7^2` under `3 ∣ N` (via `qpn_exp_ge_four_of_mod`). -/
theorem test_minExpMod_accepts :
    checkLeaf (.minExpMod 0)
      { entries := [{ p := 7, e := 2, fixed := true }, { p := 3, e := 4, fixed := false }]
        lastP := 7
        rem := 5 } = true := by
  decide

/-- Positive test: `mod8Exp` refutes `3^6` (since `3 ≡ 3 (mod 8)` requires `4 ∣ v_3`). -/
theorem test_mod8Exp_accepts :
    checkLeaf (.mod8Exp 0)
      { entries := [{ p := 3, e := 6, fixed := true }]
        lastP := 3
        rem := 6 } = true := by
  decide

/-- Negative test: `mod8Exp` rejects valid `3^4`. -/
theorem test_mod8Exp_rejects_valid :
    checkLeaf (.mod8Exp 0)
      { entries := [{ p := 3, e := 4, fixed := true }]
        lastP := 3
        rem := 6 } = false := by
  decide

/-- Positive test: `cattaneoPrime` refutes `3^2` via `13 ∣ σ(3^2) = 13` with `13 ≡ 5 (mod 8)`. -/
theorem test_cattaneoPrime_accepts :
    checkLeaf (.cattaneoPrime 0 13)
      { entries := [{ p := 3, e := 2, fixed := true }]
        lastP := 3
        rem := 6 } = true := by
  decide

/-- Positive test: `coprime` refutes `7^2` when `3` is present (`3 ∣ σ(7^2) = 57`). -/
theorem test_coprime_accepts :
    checkLeaf (.coprime 0 3)
      { entries := [{ p := 7, e := 2, fixed := true }, { p := 3, e := 4, fixed := false }]
        lastP := 7
        rem := 5 } = true := by
  decide

/-- Positive test: `touchardMod24` refutes a fixed 7-prime state with `σ(N) % 24 ∉ {3, 19}`. -/
theorem test_touchardMod24_full_accepts :
    checkLeaf .touchardMod24
      { entries :=
          [{ p := 23, e := 2, fixed := true }, { p := 19, e := 4, fixed := true },
           { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := true },
           { p := 11, e := 4, fixed := true }, { p := 5, e := 6, fixed := true },
           { p := 3, e := 4, fixed := true }]
        lastP := 23
        rem := 0 } = true := by
  decide

/-- Positive test: `oddSpecialFactors` refutes a 7-prime state with 0 special factors (even). -/
theorem test_oddSpecialFactors_accepts :
    checkLeaf .oddSpecialFactors
      { entries :=
          [{ p := 23, e := 2, fixed := false }, { p := 19, e := 4, fixed := false },
           { p := 17, e := 8, fixed := true }, { p := 13, e := 8, fixed := true },
           { p := 11, e := 4, fixed := false }, { p := 5, e := 8, fixed := true },
           { p := 3, e := 4, fixed := false }]
        lastP := 23
        rem := 0 } = true := by
  decide

/-- Negative test: `oddSpecialFactors` rejects a 7-prime state with 1 special factor (odd). -/
theorem test_oddSpecialFactors_rejects_odd :
    checkLeaf .oddSpecialFactors
      { entries :=
          [{ p := 23, e := 2, fixed := false }, { p := 19, e := 4, fixed := false },
           { p := 17, e := 2, fixed := true }, { p := 13, e := 8, fixed := true },
           { p := 11, e := 4, fixed := false }, { p := 5, e := 8, fixed := true },
           { p := 3, e := 4, fixed := false }]
        lastP := 23
        rem := 0 } = false := by
  decide

/-- Positive test: `tailStarvation` refutes a 7-prime state whose Euler upper bound is `≤ 2`
    (`(3/2) * (24/23)^6 < 2`). -/
theorem test_tailStarvation_accepts :
    checkLeaf .tailStarvation
      { entries := [{ p := 3, e := 4, fixed := false }]
        lastP := 23
        rem := 6 } = true := by
  decide

/-- Negative test: `tailStarvation` rejects an unstarved state (`(3/2) * (20/19)^6 > 2`). -/
theorem test_tailStarvation_rejects_unstarved :
    checkLeaf .tailStarvation
      { entries := [{ p := 3, e := 4, fixed := false }]
        lastP := 19
        rem := 6 } = false := by
  decide

/-- Negative test: monolithic `checkNode` rejects `.shardRef`. -/
theorem test_monolithic_rejects_shardRef :
    checkNode (.shardRef "s0") PartitionState.root = false := by
  decide

/-- Positive & negative sharded composition self-tests on a valid sub-state. -/
private def sampleSubState : PartitionState :=
  { entries := [{ p := 3, e := 4, fixed := false }]
    lastP := 23
    rem := 6 }

private def sampleShardedSpecs : List ShardSpec :=
  [{ shardId := "s0", expectedState := sampleSubState }]

private def sampleShardedMap : String → Option Div3Cert
  | "s0" => some (.leaf .tailStarvation)
  | _ => none

theorem test_skeleton_accepts_matching_shard :
    checkSkeletonNode (.shardRef "s0") sampleSubState sampleShardedSpecs = true := by
  decide

theorem test_skeleton_rejects_mismatched_state :
    checkSkeletonNode (.shardRef "s0") PartitionState.root sampleShardedSpecs = false := by
  decide

theorem test_shard_tree_passes :
    checkShardTree (.leaf .tailStarvation) sampleSubState = true := by
  decide

/-- Positive test: `ExpWitness.cyclotomic` refutes `257^8` via `r = 3 ∣ 9` and `61 ∣ σ(257^2)` (`61 ≡ 5 mod 8`). -/
theorem test_cyclotomic_cattaneo_accepts :
    checkExpWit [{ p := 3, e := 4, fixed := false }] 257 8 (.cyclotomic 3 61) = true := by
  decide

/-- Positive test: `ExpWitness.cyclotomic` refutes `65537^8` via `r = 3 ∣ 9` and `37 ∣ σ(65537^2)` (`37 ≡ 5 mod 8`). -/
theorem test_cyclotomic_65537_accepts :
    checkExpWit [{ p := 3, e := 4, fixed := false }] 65537 8 (.cyclotomic 3 37) = true := by
  decide

/-- Positive test: `ExpWitness.cyclotomic` refutes `7^8` via `r = 3 ∣ 9` and `3 ∣ σ(7^2) = 57` (coprime with `3 ∈ es`). -/
theorem test_cyclotomic_coprime_accepts :
    checkExpWit [{ p := 3, e := 4, fixed := false }] 7 8 (.cyclotomic 3 3) = true := by
  decide

/-- Negative test: `ExpWitness.cyclotomic` rejects `r` not dividing `e + 1`. -/
theorem test_cyclotomic_rejects_bad_order :
    checkExpWit [{ p := 3, e := 4, fixed := false }] 257 10 (.cyclotomic 3 61) = false := by
  decide

/-- Positive test: `eulerCeiling` refutes `{3, 5, 11}` (`(3/2)*(5/4)*(11/10) = 2.0625 ≥ 2.0522`). -/
theorem test_eulerCeiling_accepts :
    checkLeaf .eulerCeiling
      { entries :=
          [{ p := 11, e := 4, fixed := false },
           { p := 5, e := 6, fixed := false },
           { p := 3, e := 4, fixed := false }]
        lastP := 11
        rem := 4 } = true := by
  decide

/-- Negative test: `eulerCeiling` rejects `{3, 5, 17}` (`(3/2)*(5/4)*(17/16) = 1.9921875 < 2.0522`). -/
theorem test_eulerCeiling_rejects_under :
    checkLeaf .eulerCeiling
      { entries :=
          [{ p := 17, e := 2, fixed := false },
           { p := 5, e := 6, fixed := false },
           { p := 3, e := 4, fixed := false }]
        lastP := 17
        rem := 4 } = false := by
  decide

/-- Positive test: `twoPrimeSweep` closes a `rem = 2` state via wheel sweep + Euler ceiling + `minExpForDiv3`. -/
theorem test_twoPrimeSweep_accepts :
    let st : PartitionState :=
      { entries :=
          [{ p := 223, e := 4, fixed := false },
           { p := 19, e := 4, fixed := false },
           { p := 5, e := 6, fixed := false },
           { p := 3, e := 4, fixed := true }]
        lastP := 223
        rem := 2 }
    checkNode
      (.twoPrimeSweep (lNumOf st.entries) (lDenOf st.entries) (uNumOf st.entries) (uDenOf st.entries)
        224 240 1 .empty) st = true := by
  decide

/-- Negative test: unconditional `checkNode` strictly rejects `.assumeNotFermatHighExp`. -/
theorem test_unconditional_rejects_assumeNotFermatHighExp :
    checkNode .assumeNotFermatHighExp
      { entries :=
          [{ p := 65537, e := 10, fixed := false },
           { p := 257, e := 16, fixed := false },
           { p := 17, e := 8, fixed := false },
           { p := 5, e := 16, fixed := false },
           { p := 3, e := 12, fixed := false }]
        lastP := 65537
        rem := 2 } = false := by
  decide

/-- Positive test: `checkConditionalNode` accepts `.assumeNotFermatHighExp` on the high-exponent Fermat stem. -/
theorem test_conditional_accepts_fermat_high_exp :
    checkConditionalNode .assumeNotFermatHighExp
      { entries :=
          [{ p := 65537, e := 10, fixed := false },
           { p := 257, e := 16, fixed := false },
           { p := 17, e := 8, fixed := false },
           { p := 5, e := 16, fixed := false },
           { p := 3, e := 12, fixed := false }]
        lastP := 65537
        rem := 2 } = true := by
  decide

/-- Negative test: `checkConditionalNode` rejects `.assumeNotFermatHighExp` on low-exponent Fermat stem (`e_3 = 4`). -/
theorem test_conditional_rejects_low_exp :
    checkConditionalNode .assumeNotFermatHighExp
      { entries :=
          [{ p := 65537, e := 10, fixed := false },
           { p := 257, e := 16, fixed := false },
           { p := 17, e := 8, fixed := false },
           { p := 5, e := 16, fixed := false },
           { p := 3, e := 4, fixed := false }]
        lastP := 65537
        rem := 2 } = false := by
  decide

end UALBF.QPN.Div3Omega8
