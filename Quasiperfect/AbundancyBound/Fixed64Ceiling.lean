import Quasiperfect.AbundancyBound.StarvationCore

/-!
# Fixed64 Static Suffix Ceiling Soundness
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-! ### Fixed-Point Ceiling Soundness for `getStaticSuffixBound` -/

/-- Fast composite witness check for numbers ≤ 727 using the primes ≤ 23 (29^2 = 841 > 727). -/
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def hasSmallDivisor (n : ℕ) : Bool :=
  smallPrimes.any (fun d => decide (d < n) && decide (n % d = 0))

lemma not_prime_of_hasSmallDivisor {n : ℕ} (h : hasSmallDivisor n = true) :
    ¬ n.Prime := by
  unfold hasSmallDivisor at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd_mem, hdn, hmod⟩ := h
  have hd2 : 2 ≤ d := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro hp
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- Check that every integer in `[lo, lo + count)` has a small divisor. -/
def allCompositeFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, count + 1 => hasSmallDivisor lo && allCompositeFrom (lo + 1) count

lemma not_prime_of_allCompositeFrom {lo count n : ℕ}
    (h : allCompositeFrom lo count = true) (hlo : lo ≤ n) (hhi : n < lo + count) :
    ¬ n.Prime := by
  induction count generalizing lo with
  | zero => omega
  | succ c ih =>
    unfold allCompositeFrom at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact not_prime_of_hasSmallDivisor h.1
    · exact ih h.2 (by omega) (by omega)

/-- Linear-time check that a list of integers is strictly increasing starting at `lo`,
    and every integer strictly between consecutive entries is composite. -/
def checkOddPrimeListFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, p :: rest =>
    decide (lo ≤ p) &&
    allCompositeFrom lo (p - lo) &&
    checkOddPrimeListFrom (p + 1) rest

lemma checkOddPrimeListFrom_sound {lo : ℕ} {l : List ℕ}
    (h : checkOddPrimeListFrom lo l = true) :
    (∀ i (hi : i < l.length), lo ≤ l[i]) ∧
    (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j]) ∧
    (∀ p, lo ≤ p → p.Prime → (∀ x ∈ l, p ≤ x ∨ ∃ y ∈ l, p ≤ y) →
      (∃ x ∈ l, p ≤ x) → p ∈ l) := by
  induction l generalizing lo with
  | nil =>
    refine ⟨by intro i hi; simp at hi, by intro i j hi; simp at hi, ?_⟩
    intro p _ _ _ ⟨x, hx, _⟩
    simp at hx
  | cons a rest ih =>
    unfold checkOddPrimeListFrom at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h_lo_a, h_comp⟩, h_rest⟩ := h
    obtain ⟨h_ge, h_mono, h_mem⟩ := ih h_rest
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact h_lo_a
      | succ i' =>
        have := h_ge i' (Nat.lt_of_succ_lt_succ hi)
        simp only [List.getElem_cons_succ]
        omega
    · intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have := h_ge j' (Nat.lt_of_succ_lt_succ hj)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact h_mono i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hij)
    · intro p hp_lo hp_prime _ ⟨x, hx_mem, hpx⟩
      by_cases hpa : p < a
      · exact False.elim (not_prime_of_allCompositeFrom h_comp hp_lo (by omega) hp_prime)
      · by_cases hpeq : p = a
        · subst hpeq; exact List.mem_cons_self
        · have hp_gt : a + 1 ≤ p := by omega
          have h_ex : ∃ y ∈ rest, p ≤ y := by
            rcases List.mem_cons.mp hx_mem with rfl | hx_rest
            · omega
            · exact ⟨x, hx_rest, hpx⟩
          have h_in_rest := h_mem p hp_gt hp_prime (fun _ _ => Or.inr h_ex) h_ex
          exact List.mem_cons_of_mem a h_in_rest

lemma primeFactorList_check_true :
    checkOddPrimeListFrom 3 UALBF.Manifest.PRIME_FACTOR_LIST.toList = true := by
  decide +kernel

/-- Linear-time check that `bounds` satisfies the `scaleBoundCeil` recurrence over `primes`. -/
def checkBoundsRecurrence : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | prev, b :: bs, p :: ps =>
    decide (b = UALBF.Fixed64.scaleBoundCeil prev p) && checkBoundsRecurrence b bs ps
  | _, _, _ => false

def checkStaticBoundsFull : Bool :=
  match UALBF.Manifest.STATIC_SUFFIX_BOUNDS.toList with
  | [] => false
  | b0 :: bs =>
    decide (b0 = 2 ^ 64) && checkBoundsRecurrence b0 bs UALBF.Manifest.PRIME_FACTOR_LIST.toList

lemma checkStaticBoundsFull_true : checkStaticBoundsFull = true := by
  decide +kernel

/-- Every entry `PRIME_FACTOR_LIST.toList[i]` is at most `oddPrime i`. -/
lemma primeFactorList_le_oddPrime (i : ℕ)
    (hi : i < UALBF.Manifest.PRIME_FACTOR_LIST.toList.length) :
    UALBF.Manifest.PRIME_FACTOR_LIST.toList[i] ≤ oddPrime i := by
  obtain ⟨_, h_mono, h_complete⟩ := checkOddPrimeListFrom_sound primeFactorList_check_true
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra h_not_le
    have h_lt : oddPrime i < UALBF.Manifest.PRIME_FACTOR_LIST.toList[i] := Nat.lt_of_not_le h_not_le
    have h_ex : ∃ x ∈ UALBF.Manifest.PRIME_FACTOR_LIST.toList, oddPrime i ≤ x :=
      ⟨UALBF.Manifest.PRIME_FACTOR_LIST.toList[i], List.getElem_mem hi, le_of_lt h_lt⟩
    have h_mem : oddPrime i ∈ UALBF.Manifest.PRIME_FACTOR_LIST.toList :=
      h_complete (oddPrime i) (oddPrime_ge_three i) (oddPrime_prime i) (fun _ _ => Or.inr h_ex) h_ex
    rw [List.mem_iff_getElem] at h_mem
    obtain ⟨j, hj, hj_eq⟩ := h_mem
    have hj_lt_i : j < i := by
      by_contra h_not_lt
      have hi_le_j : i ≤ j := Nat.le_of_not_lt h_not_lt
      rcases eq_or_lt_of_le hi_le_j with rfl | h_i_lt_j
      · omega
      · have := h_mono i j hi hj h_i_lt_j
        omega
    have h_j_le : UALBF.Manifest.PRIME_FACTOR_LIST.toList[j] ≤ oddPrime j := ih j hj_lt_i hj
    have h_op_lt : oddPrime j < oddPrime i := oddPrime_strictMono hj_lt_i
    omega

lemma checkBoundsRecurrence_step {prev : ℕ} {bs ps : List ℕ}
    (h : checkBoundsRecurrence prev bs ps = true) :
    bs.length = ps.length ∧
    ∀ m (hm : m < bs.length),
      bs[m] = UALBF.Fixed64.scaleBoundCeil
        (if _ : m = 0 then prev else bs[m - 1]'(by omega))
        (ps[m]'(by
          have : bs.length = ps.length := by
            clear hm
            induction bs generalizing prev ps with
            | nil => cases ps <;> simp [checkBoundsRecurrence] at h ⊢
            | cons b bs' ih =>
              cases ps with
              | nil => simp [checkBoundsRecurrence] at h
              | cons p ps' =>
                simp only [checkBoundsRecurrence, Bool.and_eq_true] at h
                simp [ih h.2]
          omega)) := by
  induction bs generalizing prev ps with
  | nil =>
    cases ps with
    | nil => exact ⟨rfl, by intro m hm; simp at hm⟩
    | cons _ _ => simp [checkBoundsRecurrence] at h
  | cons b bs' ih =>
    cases ps with
    | nil => simp [checkBoundsRecurrence] at h
    | cons p ps' =>
      simp only [checkBoundsRecurrence, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h_len, h_rec⟩ := ih h.2
      refine ⟨by simp [h_len], ?_⟩
      intro m hm
      cases m with
      | zero =>
        simp [h.1]
      | succ m' =>
        have hm' : m' < bs'.length := Nat.lt_of_succ_lt_succ hm
        have hstep := h_rec m' hm'
        cases m' with
        | zero => simpa using hstep
        | succ m'' => simpa using hstep

/-- Fixed-point ceiling soundness for `UALBF.Fixed64.getStaticSuffixBound`:
    for every `k` within the manifest table, the 64.64 fixed-point value divided by `2^64`
    is a conservative upper bound on `static_suffix_bound k.toNat`. -/
theorem getStaticSuffixBound_sound (k : UInt32)
    (hk : k.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size) :
    static_suffix_bound k.toNat ≤
      (UALBF.Fixed64.getStaticSuffixBound k : ℚ) / (2 ^ 64 : ℚ) := by
  have hfull := checkStaticBoundsFull_true
  unfold checkStaticBoundsFull at hfull
  cases h_list : UALBF.Manifest.STATIC_SUFFIX_BOUNDS.toList with
  | nil => rw [h_list] at hfull; simp at hfull
  | cons b0 bs =>
    rw [h_list] at hfull
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfull
    obtain ⟨hb0, hrec⟩ := hfull
    obtain ⟨h_len_eq, h_steps⟩ := checkBoundsRecurrence_step hrec
    obtain ⟨h_ge3, _, _⟩ := checkOddPrimeListFrom_sound primeFactorList_check_true
    unfold UALBF.Fixed64.getStaticSuffixBound
    rw [dif_pos hk]
    have h_elem_eq : ∀ n (hn : n < UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size),
        UALBF.Manifest.STATIC_SUFFIX_BOUNDS[n] = (b0 :: bs)[n]'(by
          have : (b0 :: bs).length = UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size := by
            rw [← h_list]; exact Array.length_toList
          omega) := by
      intro n hn
      have h1 : UALBF.Manifest.STATIC_SUFFIX_BOUNDS[n] =
          UALBF.Manifest.STATIC_SUFFIX_BOUNDS.toList[n]'(by simpa using hn) := rfl
      rw [h1]
      congr 1
    rw [h_elem_eq k.toNat hk]
    have hk_len : k.toNat < (b0 :: bs).length := by
      have : (b0 :: bs).length = UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size := by
        rw [← h_list]; exact Array.length_toList
      omega
    suffices h_nat : ∀ n (hn : n < (b0 :: bs).length),
        static_suffix_bound n ≤ ((b0 :: bs)[n] : ℚ) / (2 ^ 64 : ℚ) by
      exact h_nat k.toNat hk_len
    intro n
    induction n with
    | zero =>
      intro _
      unfold static_suffix_bound
      rw [Finset.range_zero, Finset.prod_empty]
      simp [hb0]
      norm_num
    | succ m ih =>
      intro hn
      have hm_bs : m < bs.length := Nat.lt_of_succ_lt_succ hn
      have hm_ps : m < UALBF.Manifest.PRIME_FACTOR_LIST.toList.length := by omega
      have h_ih := ih (Nat.lt_of_succ_lt hn)
      let pm := UALBF.Manifest.PRIME_FACTOR_LIST.toList[m]
      let prev_b := (b0 :: bs)[m]'(Nat.lt_of_succ_lt hn)
      have h_pm_ge3 : 3 ≤ pm := h_ge3 m hm_ps
      have h_pm_le : pm ≤ oddPrime m := primeFactorList_le_oddPrime m hm_ps
      have h_pm_gt1 : pm > 1 := by omega
      have h_next_eq : (b0 :: bs)[m + 1] = UALBF.Fixed64.scaleBoundCeil prev_b pm := by
        have hs := h_steps m hm_bs
        cases m with
        | zero => simpa [prev_b, pm] using hs
        | succ m' => simpa [prev_b, pm] using hs
      rw [h_next_eq]
      have h_cons := UALBF.Fixed64.scaleBoundCeil_conservative prev_b pm h_pm_gt1
      have h_pm_q_gt1 : (1 : ℚ) < (pm : ℚ) := by exact_mod_cast (show 1 < pm by omega)
      have h_pm_q_sub : (0 : ℚ) < (pm : ℚ) - 1 := by linarith
      have h_anti : (oddPrime m : ℚ) / ((oddPrime m : ℚ) - 1) ≤ (pm : ℚ) / ((pm : ℚ) - 1) :=
        div_pred_antitone h_pm_q_gt1 (by exact_mod_cast h_pm_le)
      have h_cons_q : (prev_b : ℚ) * (pm : ℚ) ≤
          ((pm : ℚ) - 1) * (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) := by
        have h_cast : ((prev_b * pm : ℕ) : ℚ) ≤
            (((pm - 1) * UALBF.Fixed64.scaleBoundCeil prev_b pm : ℕ) : ℚ) := by
          exact_mod_cast h_cons
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ pm), Nat.cast_one] at h_cast
        exact h_cast
      have h_scale_q : (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((pm : ℚ) / ((pm : ℚ) - 1)) ≤
          (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) / (2 ^ 64 : ℚ) := by
        have h_264 : (0 : ℚ) < (2 ^ 64 : ℚ) := by norm_num
        rw [_root_.div_mul_div_comm, div_le_div_iff₀ (mul_pos h_264 h_pm_q_sub) h_264]
        have h_mul := mul_le_mul_of_nonneg_right h_cons_q (le_of_lt h_264)
        linarith
      unfold static_suffix_bound at h_ih ⊢
      rw [Finset.prod_range_succ]
      have h_fac_pos : (0 : ℚ) ≤ (oddPrime m : ℚ) / ((oddPrime m : ℚ) - 1) :=
        le_of_lt (euler_factor_pos (oddPrime_prime m))
      have h_bound_nonneg : (0 : ℚ) ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) := by positivity
      calc (∏ i ∈ Finset.range m, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))) *
              ((oddPrime m : ℚ) / ((oddPrime m : ℚ) - 1))
          ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((oddPrime m : ℚ) / ((oddPrime m : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_right h_ih h_fac_pos
        _ ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((pm : ℚ) / ((pm : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left h_anti h_bound_nonneg
        _ ≤ (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) / (2 ^ 64 : ℚ) := h_scale_q

/-- Linear-time check that a single offset row `row` in `STATIC_SUFFIX_BOUNDS_OFFSET`
    starts at `2^64` and follows the `scaleBoundCeil` recurrence over
    `PRIME_FACTOR_LIST[offset .. offset + row.length - 1]`. -/
def checkStaticBoundsOffsetRow (offset : ℕ) (row : List ℕ) : Bool :=
  match row with
  | [] => false
  | b0 :: bs =>
    decide (b0 = 2 ^ 64) &&
    decide (offset + bs.length ≤ UALBF.Manifest.PRIME_FACTOR_LIST.toList.length) &&
    checkBoundsRecurrence b0 bs
      ((UALBF.Manifest.PRIME_FACTOR_LIST.toList.drop offset).take bs.length)

def checkStaticBoundsOffsetRows : ℕ → List (Array ℕ) → Bool
  | _, [] => true
  | offset, row :: rest =>
    checkStaticBoundsOffsetRow offset row.toList &&
    checkStaticBoundsOffsetRows (offset + 1) rest

def checkStaticBoundsOffsetFull : Bool :=
  checkStaticBoundsOffsetRows 0 UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.toList

lemma checkStaticBoundsOffsetFull_true : checkStaticBoundsOffsetFull = true := by
  decide +kernel

lemma checkStaticBoundsOffsetRows_getElem {start : ℕ} {rows : List (Array ℕ)}
    (h : checkStaticBoundsOffsetRows start rows = true) :
    ∀ i (hi : i < rows.length),
      checkStaticBoundsOffsetRow (start + i) rows[i].toList = true := by
  induction rows generalizing start with
  | nil => intro i hi; simp at hi
  | cons r rest ih =>
    unfold checkStaticBoundsOffsetRows at h
    rw [Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have h_ih := ih h.2 i' hi'
      have h_add : start + 1 + i' = start + (i' + 1) := by omega
      rw [h_add] at h_ih
      simpa using h_ih

/-- Fixed-point ceiling soundness for `UALBF.Fixed64.getStaticSuffixBoundFrom`:
    for every `(offset, k)` within `STATIC_SUFFIX_BOUNDS_OFFSET`, the Q64.64 fixed-point
    value divided by `2^64` is a conservative upper bound on `static_suffix_bound_from offset k`. -/
theorem getStaticSuffixBoundFrom_sound (offset k : UInt32)
    (hoff : offset.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.size)
    (hk : k.toNat < (UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET[offset.toNat]'hoff).size) :
    static_suffix_bound_from offset.toNat k.toNat ≤
      (UALBF.Fixed64.getStaticSuffixBoundFrom offset k : ℚ) / (2 ^ 64 : ℚ) := by
  have hfull := checkStaticBoundsOffsetFull_true
  unfold checkStaticBoundsOffsetFull at hfull
  have hoff_list : offset.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.toList.length := by
    simpa using hoff
  have hrow_check := checkStaticBoundsOffsetRows_getElem hfull offset.toNat hoff_list
  simp only [Nat.zero_add] at hrow_check
  unfold UALBF.Fixed64.getStaticSuffixBoundFrom
  rw [dif_pos hoff]
  dsimp only
  rw [dif_pos hk]
  set row := UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET[offset.toNat]'hoff
  have hrow_eq : UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.toList[offset.toNat]'hoff_list = row :=
    rfl
  rw [hrow_eq] at hrow_check
  unfold checkStaticBoundsOffsetRow at hrow_check
  cases h_list : row.toList with
  | nil => rw [h_list] at hrow_check; simp at hrow_check
  | cons b0 bs =>
    rw [h_list] at hrow_check
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow_check
    obtain ⟨⟨hb0, h_off_len⟩, hrec⟩ := hrow_check
    obtain ⟨_, h_steps⟩ := checkBoundsRecurrence_step hrec
    obtain ⟨h_ge3, _, _⟩ := checkOddPrimeListFrom_sound primeFactorList_check_true
    have h_elem_eq : ∀ n (hn : n < row.size),
        row[n] = (b0 :: bs)[n]'(by
          have : (b0 :: bs).length = row.size := by
            rw [← h_list]; exact Array.length_toList
          omega) := by
      intro n hn
      have h1 : row[n] = row.toList[n]'(by simpa using hn) := rfl
      rw [h1]
      congr 1
    rw [h_elem_eq k.toNat hk]
    have hk_len : k.toNat < (b0 :: bs).length := by
      have : (b0 :: bs).length = row.size := by
        rw [← h_list]; exact Array.length_toList
      omega
    suffices h_nat : ∀ n (hn : n < (b0 :: bs).length),
        static_suffix_bound_from offset.toNat n ≤ ((b0 :: bs)[n] : ℚ) / (2 ^ 64 : ℚ) by
      exact h_nat k.toNat hk_len
    intro n
    induction n with
    | zero =>
      intro _
      unfold static_suffix_bound_from
      rw [Finset.range_zero, Finset.prod_empty]
      simp [hb0]
      norm_num
    | succ m ih =>
      intro hn
      have hm_bs : m < bs.length := Nat.lt_of_succ_lt_succ hn
      have hm_ps : offset.toNat + m < UALBF.Manifest.PRIME_FACTOR_LIST.toList.length := by omega
      have h_ih := ih (Nat.lt_of_succ_lt hn)
      let pm := UALBF.Manifest.PRIME_FACTOR_LIST.toList[offset.toNat + m]
      let prev_b := (b0 :: bs)[m]'(Nat.lt_of_succ_lt hn)
      have h_pm_ge3 : 3 ≤ pm := h_ge3 (offset.toNat + m) hm_ps
      have h_pm_le : pm ≤ oddPrime (offset.toNat + m) :=
        primeFactorList_le_oddPrime (offset.toNat + m) hm_ps
      have h_pm_gt1 : pm > 1 := by omega
      have h_slice_elem :
          ((UALBF.Manifest.PRIME_FACTOR_LIST.toList.drop offset.toNat).take bs.length)[m]'(by
            have hlen_p : UALBF.Manifest.PRIME_FACTOR_LIST.toList.length =
                UALBF.Manifest.PRIME_FACTOR_LIST.size := Array.length_toList
            simp only [List.length_take, List.length_drop]
            omega) = pm := by
        simp [pm, List.getElem_take, List.getElem_drop]
      have h_next_eq : (b0 :: bs)[m + 1] = UALBF.Fixed64.scaleBoundCeil prev_b pm := by
        have hs := h_steps m hm_bs
        rw [h_slice_elem] at hs
        cases m with
        | zero => simpa [prev_b, pm] using hs
        | succ m' => simpa [prev_b, pm] using hs
      rw [h_next_eq]
      have h_cons := UALBF.Fixed64.scaleBoundCeil_conservative prev_b pm h_pm_gt1
      have h_pm_q_gt1 : (1 : ℚ) < (pm : ℚ) := by exact_mod_cast (show 1 < pm by omega)
      have h_pm_q_sub : (0 : ℚ) < (pm : ℚ) - 1 := by linarith
      have h_anti : (oddPrime (offset.toNat + m) : ℚ) / ((oddPrime (offset.toNat + m) : ℚ) - 1) ≤
          (pm : ℚ) / ((pm : ℚ) - 1) :=
        div_pred_antitone h_pm_q_gt1 (by exact_mod_cast h_pm_le)
      have h_cons_q : (prev_b : ℚ) * (pm : ℚ) ≤
          ((pm : ℚ) - 1) * (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) := by
        have h_cast : ((prev_b * pm : ℕ) : ℚ) ≤
            (((pm - 1) * UALBF.Fixed64.scaleBoundCeil prev_b pm : ℕ) : ℚ) := by
          exact_mod_cast h_cons
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ pm), Nat.cast_one] at h_cast
        exact h_cast
      have h_scale_q : (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((pm : ℚ) / ((pm : ℚ) - 1)) ≤
          (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) / (2 ^ 64 : ℚ) := by
        have h_264 : (0 : ℚ) < (2 ^ 64 : ℚ) := by norm_num
        rw [_root_.div_mul_div_comm, div_le_div_iff₀ (mul_pos h_264 h_pm_q_sub) h_264]
        have h_mul := mul_le_mul_of_nonneg_right h_cons_q (le_of_lt h_264)
        linarith
      unfold static_suffix_bound_from at h_ih ⊢
      rw [Finset.prod_range_succ]
      have h_fac_pos :
          (0 : ℚ) ≤ (oddPrime (offset.toNat + m) : ℚ) / ((oddPrime (offset.toNat + m) : ℚ) - 1) :=
        le_of_lt (euler_factor_pos (oddPrime_prime (offset.toNat + m)))
      have h_bound_nonneg : (0 : ℚ) ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) := by positivity
      calc (∏ i ∈ Finset.range m,
              ((oddPrime (offset.toNat + i) : ℚ) / ((oddPrime (offset.toNat + i) : ℚ) - 1))) *
              ((oddPrime (offset.toNat + m) : ℚ) / ((oddPrime (offset.toNat + m) : ℚ) - 1))
          ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) *
              ((oddPrime (offset.toNat + m) : ℚ) / ((oddPrime (offset.toNat + m) : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_right h_ih h_fac_pos
        _ ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((pm : ℚ) / ((pm : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left h_anti h_bound_nonneg
        _ ≤ (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) / (2 ^ 64 : ℚ) := h_scale_q

end UALBF.QPN.AbundancyBound
