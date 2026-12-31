import NumberTheory.BHV.CarmichaelBounds

/-!
# Bilu–Hanrot–Voutier (2001) Defective Lucas Pair Table (`n ≤ 30`)

We formalize the sporadic defective Lucas pairs from Bilu–Hanrot–Voutier (2001, Table 1)
together with a pure-kernel `Bool` verifier (`isDefectiveEntryBool`) and an explicit
soundness theorem (`isDefectiveEntryBool_sound`) proving—using pure kernel `decide`
(zero `native_decide`, zero `sorry`, zero custom axioms)—that every entry in
`bhvSporadicTable` is coprime, non-degenerate (`D ≠ 0`), and possesses NO primitive
prime divisor.
-/

namespace NumberTheory.BHV

/-- An entry `(P, Q, n)` representing a defective Lucas pair at index `n`. -/
structure BHVDefectiveEntry where
  P : ℤ
  Q : ℤ
  n : ℕ
  deriving DecidableEq, Repr

/-- Fast structurally recursive Euclidean GCD using kernel-accelerated `Nat.mod`. -/
def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | _, a, 0 => a
  | 0, a, _ => a
  | fuel + 1, a, b => gcdFuel fuel b (a % b)

private lemma gcdFuel_dvd_gcd : ∀ fuel a b, Nat.gcd a b ∣ gcdFuel fuel a b
  | _, a, 0 => by simp [gcdFuel]
  | 0, a, b + 1 => by simp [gcdFuel, Nat.gcd_dvd_left]
  | fuel + 1, a, b + 1 => by
      simp only [gcdFuel]
      have h := gcdFuel_dvd_gcd fuel (b + 1) (a % (b + 1))
      rwa [Nat.gcd_comm (b + 1), ← Nat.gcd_rec, Nat.gcd_comm] at h

/-- Repeatedly divides `u` by a verified common divisor `g` of `u` and `m` to strip all
    prime factors shared with `m`. -/
def stripFactors (u m : ℕ) : ℕ → ℕ
  | 0 => u
  | fuel + 1 =>
    if u ≤ 1 || m == 0 then u
    else
      let g := gcdFuel 24 u m
      if g ≤ 1 || u % g != 0 || m % g != 0 then u else stripFactors (u / g) m fuel

/-- Strips all prime factors of `u` that divide any element of `ms`. -/
def stripFactorsList (u : ℕ) (ms : List ℕ) : ℕ :=
  ms.foldl (fun acc m => if acc ≤ 1 then acc else stripFactors acc m 8) u

/-- Pure-kernel decidable verifier checking that `e = (P, Q, n)` is coprime, has `D ≠ 0`,
    `n ≥ 2`, and that `U_n(P, Q)` has NO primitive prime divisor (every prime factor of
    `|U_n(P, Q)|` divides either `|D|` or some `|U_k(P, Q)|` with `1 ≤ k < n` and `k ∣ n`). -/
def isDefectiveEntryBool (e : BHVDefectiveEntry) : Bool :=
  let u := (lucasUPair e.P e.Q e.n).1.natAbs
  let disc := e.P * e.P - 4 * e.Q
  let d := disc.natAbs
  let prevs := ((List.range e.n).filter (fun k => (1 ≤ k) && (e.n % k == 0))).map
    (fun k => (lucasUPair e.P e.Q k).1.natAbs)
  (gcdFuel 24 e.P.natAbs e.Q.natAbs == 1) && (disc != 0) && (2 ≤ e.n) &&
    (stripFactorsList u (d :: prevs) == 1)

/-! ### Soundness of `stripFactors` and `isDefectiveEntryBool` -/

/-- If prime `q ∣ u` and `¬ (q ∣ m)`, then `q ∣ stripFactors u m fuel`. -/
private lemma dvd_stripFactors {u m q : ℕ} (hq : q.Prime) (hqu : q ∣ u) (hqm : ¬ (q ∣ m)) :
    ∀ fuel, q ∣ stripFactors u m fuel := by
  intro fuel
  induction fuel generalizing u with
  | zero => exact hqu
  | succ fuel ih =>
    simp only [stripFactors]
    split_ifs with hskip hcond
    · exact hqu
    · exact hqu
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_le,
        Decidable.not_not] at hcond
      set g := gcdFuel 24 u m
      obtain ⟨⟨_, hu_mod⟩, hm_mod⟩ := hcond
      have hgu : g ∣ u := Nat.dvd_of_mod_eq_zero hu_mod
      have hgm : g ∣ m := Nat.dvd_of_mod_eq_zero hm_mod
      have hqg : ¬ (q ∣ g) := fun h => hqm (dvd_trans h hgm)
      have hq_div : q ∣ u / g := by
        have hmul : g * (u / g) = u := Nat.mul_div_cancel' hgu
        rw [← hmul] at hqu
        exact (hq.dvd_mul.mp hqu).resolve_left hqg
      exact ih hq_div

/-- If prime `q ∣ u` and `q ∤ m` for all `m ∈ ms`, then `q ∣ stripFactorsList u ms`. -/
private lemma dvd_stripFactorsList {u q : ℕ} (hq : q.Prime) (ms : List ℕ)
    (hqu : q ∣ u) (hall : ∀ m ∈ ms, ¬ (q ∣ m)) :
    q ∣ stripFactorsList u ms := by
  unfold stripFactorsList
  induction ms generalizing u with
  | nil => exact hqu
  | cons m ms ih =>
    simp only [List.foldl_cons]
    have hqm : ¬ (q ∣ m) := hall m (List.mem_cons_self ..)
    have hrest : ∀ x ∈ ms, ¬ (q ∣ x) := fun x hx => hall x (List.mem_cons_of_mem m hx)
    split_ifs with hle
    · exact ih hqu hrest
    · exact ih (dvd_stripFactors hq hqu hqm 8) hrest

/-- Explicit soundness theorem for `isDefectiveEntryBool`: if `isDefectiveEntryBool e = true`,
    then `IsCoprime e.P e.Q`, `lucasDisc e.P e.Q ≠ 0`, `2 ≤ e.n`, and `U_{e.n}(e.P, e.Q)`
    has NO primitive prime divisor. -/
@[ualbf_core_theorem]
theorem isDefectiveEntryBool_sound (e : BHVDefectiveEntry)
    (h : isDefectiveEntryBool e = true) :
    IsCoprime e.P e.Q ∧ lucasDisc e.P e.Q ≠ 0 ∧ 2 ≤ e.n ∧
      ∀ q : ℕ, ¬ IsPrimitivePrimeDivisor e.P e.Q e.n q := by
  unfold isDefectiveEntryBool at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  have hdisc_eq : e.P * e.P - 4 * e.Q = lucasDisc e.P e.Q := by unfold lucasDisc; ring
  rw [hdisc_eq] at h
  obtain ⟨⟨⟨hgcd, hD⟩, hn⟩, hstrip⟩ := h
  have hcop : IsCoprime e.P e.Q := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd]
    have hdvd := gcdFuel_dvd_gcd 24 e.P.natAbs e.Q.natAbs
    rw [hgcd] at hdvd
    exact Nat.dvd_one.mp hdvd
  refine ⟨hcop, hD, hn, fun q hprim => ?_⟩
  rcases hprim with ⟨hq, hq_Un, hq_ndvd_D, hq_ndvd_prev⟩
  have hqu : q ∣ (lucasUPair e.P e.Q e.n).1.natAbs := by
    rw [lucasUPair_eq]; exact Int.ofNat_dvd_left.mp hq_Un
  have hall : ∀ m ∈ (lucasDisc e.P e.Q).natAbs ::
      (((List.range e.n).filter (fun k => (1 ≤ k) && (e.n % k == 0))).map
        (fun k => (lucasUPair e.P e.Q k).1.natAbs)), ¬ (q ∣ m) := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact fun hqD => hq_ndvd_D (Int.ofNat_dvd_left.mpr hqD)
    · simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hmem
      obtain ⟨k, ⟨hkn, hk1, _⟩, rfl⟩ := hmem
      rw [lucasUPair_eq]
      exact fun hqk => hq_ndvd_prev k hk1 hkn (Int.ofNat_dvd_left.mpr hqk)
  have hq1 : q ∣ 1 := by
    rw [← hstrip]
    exact dvd_stripFactorsList hq _ hqu hall
  exact hq.not_dvd_one hq1

/-! ### Bilu–Hanrot–Voutier (2001) Sporadic Defective Table (`n ≤ 30`) -/

/-- Sporadic defective Lucas pairs from Bilu–Hanrot–Voutier (2001, Table 1) with `P > 0`
    (every pair `(P, Q)` is equivalent to `(-P, Q)` via `isPrimitivePrimeDivisor_neg_P`).
    Index `n = 6` admits infinite parametric defective families (`n6_infinite_defective_family`),
    so verified `n = 6` examples are separated into `bhvIndexSixExamples`. -/
def bhvSporadicTable : List BHVDefectiveEntry :=
  [ -- n = 5
    ⟨1, -1, 5⟩, ⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨1, 4, 5⟩, ⟨2, 11, 5⟩, ⟨12, 55, 5⟩, ⟨12, 377, 5⟩,
    -- n = 7
    ⟨1, 2, 7⟩, ⟨1, 5, 7⟩,
    -- n = 8
    ⟨1, 2, 8⟩, ⟨2, 7, 8⟩,
    -- n = 10
    ⟨2, 3, 10⟩, ⟨5, 7, 10⟩, ⟨5, 18, 10⟩,
    -- n = 12
    ⟨1, -1, 12⟩, ⟨1, 2, 12⟩, ⟨1, 3, 12⟩, ⟨1, 4, 12⟩, ⟨1, 5, 12⟩, ⟨2, 15, 12⟩,
    -- n = 13
    ⟨1, 2, 13⟩,
    -- n = 18
    ⟨1, 2, 18⟩,
    -- n = 30
    ⟨1, 2, 30⟩ ]

/-- Pure-kernel verification that every entry in `bhvSporadicTable` passes `isDefectiveEntryBool`. -/
private lemma bhvSporadicTable_check :
    ∀ e ∈ bhvSporadicTable, isDefectiveEntryBool e = true := by
  intro e he
  simp only [bhvSporadicTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · have h30 : (lucasUPair 1 2 30).1 = -24475 := rfl
    simp only [isDefectiveEntryBool, h30]; rfl

/-- **Verified BHV Sporadic Defective Table**: every entry in `bhvSporadicTable` (including
    the largest sporadic exception `(P, Q, n) = (1, 2, 30)`) is a valid coprime non-degenerate
    Lucas pair with ZERO primitive prime divisors, verified purely in the Lean kernel. -/
@[ualbf_core_theorem]
theorem bhvSporadicTable_all_defective :
    ∀ e ∈ bhvSporadicTable,
      IsCoprime e.P e.Q ∧ lucasDisc e.P e.Q ≠ 0 ∧ 2 ≤ e.n ∧
        ∀ q : ℕ, ¬ IsPrimitivePrimeDivisor e.P e.Q e.n q := by
  intro e he
  exact isDefectiveEntryBool_sound e (bhvSporadicTable_check e he)

/-! ### Exact `n = 6` Defective Characterization & Infinite Parametric Family -/

/-- Closed form for the 6th Lucas cyclotomic factor: `Φ_6*(P, Q) = P² - 3Q`. -/
lemma lucasCyclotomic_six_eq (P Q : ℤ) :
    lucasCyclotomic 6 P Q = P ^ 2 - 3 * Q := by
  unfold lucasCyclotomic
  have htot : (6 : ℕ).totient = 2 := by decide
  rw [htot]
  simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
    Nat.reduceDiv, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, mul_one,
    Polynomial.cyclotomic_six]
  have hc1 : ((Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ).coeff 1) = -1 := by
    simp [Polynomial.coeff_X, Polynomial.coeff_one]
  have hc0 : ((Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ).coeff 0) = 1 := by
    simp [Polynomial.coeff_X, Polynomial.coeff_one]
  rw [hc1, hc0]
  simp [lucasV]
  ring

/-- **Exact `n = 6` Defective Characterization**: for coprime `(P, Q)` with `D ≠ 0`,
    `U_6(P, Q)` has NO primitive prime divisor if and only if every prime factor of
    `|P² - 3Q|` lies in `{2, 3}`. -/
@[ualbf_core_theorem]
theorem defective_index_six_iff {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) :
    (∀ q : ℕ, ¬ IsPrimitivePrimeDivisor P Q 6 q) ↔
      ∀ q : ℕ, q.Prime → q ∣ (P ^ 2 - 3 * Q).natAbs → q = 2 ∨ q = 3 := by
  constructor
  · intro hdef q hq hqd
    by_contra hne
    push Not at hne
    have hq_ndvd6 : ¬ (q ∣ 6) := by
      intro hq6
      have hle := Nat.le_of_dvd (by decide) hq6
      have h2 := hq.two_le
      interval_cases q <;> norm_num at hq <;> simp_all
    have hq_phi : (q : ℤ) ∣ lucasCyclotomic 6 P Q := by
      rw [lucasCyclotomic_six_eq]
      exact Int.ofNat_dvd_left.mpr hqd
    exact hdef q (isPrimitive_of_dvd_lucasCyclotomic_not_dvd hcop hD (by decide) hq hq_phi hq_ndvd6)
  · intro hall q hprim
    rcases hprim with ⟨hq, hq_U6, _, hq_ndvd_prev⟩
    have hU6 : lucasU P Q 6 = lucasU P Q 2 * lucasU P Q 3 * (P ^ 2 - 3 * Q) := by
      simp [lucasU]; ring
    rw [hU6] at hq_U6
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hq_ndvd2 : ¬ ((q : ℤ) ∣ lucasU P Q 2) := hq_ndvd_prev 2 (by decide) (by decide)
    have hq_ndvd3 : ¬ ((q : ℤ) ∣ lucasU P Q 3) := hq_ndvd_prev 3 (by decide) (by decide)
    have hq_phi : (q : ℤ) ∣ P ^ 2 - 3 * Q := by
      rcases hqZ.dvd_or_dvd hq_U6 with h23 | hphi
      · rcases hqZ.dvd_or_dvd h23 with h2 | h3
        · exact absurd h2 hq_ndvd2
        · exact absurd h3 hq_ndvd3
      · exact hphi
    rcases hall q hq (Int.ofNat_dvd_left.mp hq_phi) with rfl | rfl
    · have hU2 : lucasU P Q 2 = P := by simp [lucasU]
      have hU3 : lucasU P Q 3 = P ^ 2 - Q := by simp [lucasU]; ring
      rw [hU2] at hq_ndvd2; rw [hU3] at hq_ndvd3
      obtain ⟨c, hc⟩ := hq_phi
      push_cast at hc
      exact hq_ndvd3 ⟨c + Q, by push_cast; linarith⟩
    · have hU2 : lucasU P Q 2 = P := by simp [lucasU]
      rw [hU2] at hq_ndvd2
      obtain ⟨c, hc⟩ := hq_phi
      push_cast at hc
      have h3P2 : ((3 : ℕ) : ℤ) ∣ P ^ 2 := ⟨c + Q, by push_cast; linarith⟩
      exact hq_ndvd2 (hqZ.dvd_of_dvd_pow h3P2)

/-- Equivalent `{2, 3}`-power characterization for `n = 6`: for coprime `(P, Q)` with `D ≠ 0`,
    `U_6(P, Q)` has NO primitive prime divisor if and only if `|P² - 3Q| = 2^a * 3^b` with `b ≤ 1`. -/
@[ualbf_core_theorem]
theorem defective_index_six_iff_two_three_pow {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q ≠ 0) :
    (∀ q : ℕ, ¬ IsPrimitivePrimeDivisor P Q 6 q) ↔
      ∃ a b : ℕ, b ≤ 1 ∧ (P ^ 2 - 3 * Q).natAbs = 2 ^ a * 3 ^ b := by
  rw [defective_index_six_iff hcop hD]
  have hne0 : (P ^ 2 - 3 * Q).natAbs ≠ 0 := by
    intro h0
    have heq : P ^ 2 = 3 * Q := by omega
    have h3P : (3 : ℤ) ∣ P := (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow
      (show ((3 : ℕ) : ℤ) ∣ P ^ 2 from ⟨Q, by push_cast; exact heq⟩)
    obtain ⟨k, rfl⟩ := h3P
    have h3Q : (3 : ℤ) ∣ Q := ⟨k ^ 2, by nlinarith⟩
    obtain ⟨u, v, huv⟩ := hcop
    have h31 : (3 : ℤ) ∣ 1 := by
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right ⟨k, rfl⟩ u) (dvd_mul_of_dvd_right h3Q v)
    exact Nat.prime_three.not_dvd_one (Int.ofNat_dvd.mp h31)
  have hnot9 : ¬ (9 ∣ (P ^ 2 - 3 * Q).natAbs) := by
    intro h9
    have h9Z : (9 : ℤ) ∣ P ^ 2 - 3 * Q := Int.ofNat_dvd_left.mpr h9
    obtain ⟨c, hc⟩ := h9Z
    have h3P : (3 : ℤ) ∣ P := (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow
      (show ((3 : ℕ) : ℤ) ∣ P ^ 2 from ⟨3 * c + Q, by push_cast; linarith⟩)
    obtain ⟨k, rfl⟩ := h3P
    have h3Q : (3 : ℤ) ∣ Q := ⟨k ^ 2 - c, by nlinarith⟩
    obtain ⟨u, v, huv⟩ := hcop
    have h31 : (3 : ℤ) ∣ 1 := by
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right ⟨k, rfl⟩ u) (dvd_mul_of_dvd_right h3Q v)
    exact Nat.prime_three.not_dvd_one (Int.ofNat_dvd.mp h31)
  constructor
  · intro hall
    have haux : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = 2 ∨ q = 3) →
        ∃ a b : ℕ, m = 2 ^ a * 3 ^ b := by
      intro m; induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm hpr
        by_cases hm1 : m = 1
        · exact ⟨0, 0, by simp [hm1]⟩
        · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
          obtain ⟨m', hm'⟩ := hqm
          have hm'_pos : 0 < m' := by nlinarith [hq.two_le]
          obtain ⟨a, b, hab⟩ := ih m' (by nlinarith [hq.two_le]) hm'_pos
            (fun r hr hrd => hpr r hr (dvd_trans hrd ⟨q, by linarith⟩))
          rcases hpr q hq ⟨m', hm'⟩ with rfl | rfl
          · exact ⟨a + 1, b, by rw [hm', hab, pow_succ']; ring⟩
          · exact ⟨a, b + 1, by rw [hm', hab, pow_succ']; ring⟩
    obtain ⟨a, b, hab⟩ := haux _ (Nat.pos_of_ne_zero hne0) hall
    have hb1 : b ≤ 1 := by
      by_contra hlt
      apply hnot9
      rw [hab]
      exact dvd_mul_of_dvd_right (dvd_trans (show 3 ^ 2 ∣ 3 ^ b from Nat.pow_dvd_pow 3 (by omega)) (dvd_refl _)) _
    exact ⟨a, b, hb1, hab⟩
  · rintro ⟨a, b, _, hab⟩ q hq hqd
    rw [hab] at hqd
    rcases hq.dvd_mul.mp hqd with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3))

/-- **Infinite `n = 6` Defective Family (`D > 0`)**: for every `m ≥ 1`, the pair
    `(P, Q) = (1, (1 - 4^m) / 3)` is coprime with positive discriminant `D > 0`
    and has ZERO primitive prime divisors at index `n = 6`. -/
@[ualbf_core_theorem]
theorem n6_infinite_defective_family (m : ℕ) (hm : 1 ≤ m) :
    let Q : ℤ := (1 - (4 : ℤ) ^ m) / 3
    IsCoprime (1 : ℤ) Q ∧ 0 < lucasDisc 1 Q ∧
      ∀ q : ℕ, ¬ IsPrimitivePrimeDivisor 1 Q 6 q := by
  have h3dvd : ∀ k : ℕ, (3 : ℤ) ∣ 1 - (4 : ℤ) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨4 * c - 1, by rw [pow_succ]; linarith⟩
  set Q : ℤ := (1 - (4 : ℤ) ^ m) / 3
  have h3Q : 3 * Q = 1 - (4 : ℤ) ^ m := Int.mul_ediv_cancel' (h3dvd m)
  have h4m : (4 : ℤ) ≤ (4 : ℤ) ^ m := by
    have : (4 : ℤ) ^ 1 ≤ (4 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using this
  have hD_pos : 0 < lucasDisc 1 Q := by
    unfold lucasDisc; linarith
  refine ⟨isCoprime_one_left, hD_pos, ?_⟩
  rw [defective_index_six_iff isCoprime_one_left (ne_of_gt hD_pos)]
  intro q hq hqd
  have hval : (1 : ℤ) ^ 2 - 3 * Q = (2 : ℤ) ^ (2 * m) := by
    rw [h3Q, show (2 : ℤ) ^ (2 * m) = ((2 : ℤ) ^ 2) ^ m by rw [pow_mul]]
    norm_num
  rw [hval] at hqd
  have hnat : ((2 : ℤ) ^ (2 * m)).natAbs = 2 ^ (2 * m) := by
    rw [Int.natAbs_pow]; rfl
  rw [hnat] at hqd
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd))

/-- Verified `n = 6` defective examples (including the Mersenne pair `(3, 2)` and Fibonacci
    `(1, -1)`, plus members of the infinite `n = 6` parametric families with `D > 0`). -/
def bhvIndexSixExamples : List BHVDefectiveEntry :=
  [ ⟨3, 2, 6⟩, ⟨1, -1, 6⟩, ⟨1, -5, 6⟩, ⟨3, -1, 6⟩, ⟨3, 1, 6⟩, ⟨7, 11, 6⟩ ]

private lemma bhvIndexSixExamples_check :
    ∀ e ∈ bhvIndexSixExamples, isDefectiveEntryBool e = true := by
  intro e he
  simp only [bhvIndexSixExamples, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every entry in `bhvIndexSixExamples` is coprime, non-degenerate, and defective at `n = 6`,
    verified purely in the Lean kernel. -/
@[ualbf_core_theorem]
theorem bhvIndexSixExamples_all_defective :
    ∀ e ∈ bhvIndexSixExamples,
      IsCoprime e.P e.Q ∧ lucasDisc e.P e.Q ≠ 0 ∧ 2 ≤ e.n ∧
        ∀ q : ℕ, ¬ IsPrimitivePrimeDivisor e.P e.Q e.n q := by
  intro e he
  exact isDefectiveEntryBool_sound e (bhvIndexSixExamples_check e he)

end NumberTheory.BHV
