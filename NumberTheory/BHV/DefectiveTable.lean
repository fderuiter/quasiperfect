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
    (every pair `(P, Q)` is equivalent to `(-P, Q)` via `isPrimitivePrimeDivisor_neg_P`). -/
def bhvSporadicTable : List BHVDefectiveEntry :=
  [ -- n = 5
    ⟨1, -1, 5⟩, ⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨1, 4, 5⟩, ⟨2, 11, 5⟩, ⟨12, 55, 5⟩, ⟨12, 377, 5⟩,
    -- n = 6 (sporadic D > 0 Mersenne pair)
    ⟨3, 2, 6⟩, ⟨1, -1, 6⟩,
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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end NumberTheory.BHV
