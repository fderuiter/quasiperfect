import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
/-!
# Pure Quadratic-Residue and Prime-Power Survival Cardinality

General number-theoretic cardinality theorems with ZERO `IsQuasiperfect` hypotheses
and ZERO imports from `UALBF.QPN.*`:

- `card_quadImage`: for every odd prime `q`, the image of `m ↦ 2 * m^2 + 1` in `ZMod q`
  has cardinality `(q + 1) / 2`.
- `card_quadImageNonzero`: restricting to `m ≠ 0` in `ZMod q` (`q ∤ m`) yields
  cardinality `(q - 1) / 2`, disjoint from `{1}`.
- `card_quadResidues` / `card_quadResiduesNonzero`: exact `ℕ`-residue counterparts on
  `Finset.range q`.
- `card_lifted_prime_pow_survival_gen` / `card_lifted_prime_pow_survival`: algebraic
  closed-form cardinality `p^(e - f) + ((p - 1) / 2) * p^(e - 1)` (and
  `1 + ((p - 1) / 2) * p^(e - 1)` for `f = e`) for lifted prime-power survival sets
  modulo `p^e`, verifying in constant kernel time for arbitrarily large moduli.
- `card_crt_disjoint_union_survival`: Chinese Remainder Theorem cardinality formula
  for joint coprime modular survival sets on `Finset.range (a * b)`.
-/

namespace NumberTheory.QuadraticObstruction

/-! ### Part 1: Image of `m ↦ 2 * m^2 + 1` in `ZMod q` -/

/-- Image of `m ↦ 2 * m^2 + 1` in `ZMod q`. -/
def quadImage (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.image (fun m : ZMod q => 2 * m ^ 2 + 1)

/-- Image of `m ↦ 2 * m^2 + 1` over nonzero residues `m ≠ 0` in `ZMod q`. -/
def quadImageNonzero (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  (Finset.univ.filter (fun m : ZMod q => m ≠ 0)).image (fun m : ZMod q => 2 * m ^ 2 + 1)

/-- Canonical `ℕ`-residue image of `m ↦ (2 * m^2 + 1) % q` for `m ∈ Finset.range q`. -/
def quadResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).image (fun m => (2 * m ^ 2 + 1) % q)

/-- Canonical `ℕ`-residue image of `m ↦ (2 * m^2 + 1) % q` for `0 < m < q`. -/
def quadResiduesNonzero (q : ℕ) : Finset ℕ :=
  ((Finset.range q).filter (fun m => m ≠ 0)).image (fun m => (2 * m ^ 2 + 1) % q)

private lemma two_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ q := hq.two_le
  exact hq_odd (by omega)

private lemma neg_ne_self_zmod {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    {m : ZMod q} (hm : m ≠ 0) : -m ≠ m := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro h
  have h2m : (2 : ZMod q) * m = 0 := by
    calc (2 : ZMod q) * m = m + m := by ring
      _ = m + (-m) := by rw [h]
      _ = 0 := add_neg_cancel m
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq_odd
  exact (mul_eq_zero.mp h2m).elim h2ne hm

private lemma card_nonzero_squares_zmod {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    ((Finset.univ.filter (fun m : ZMod q => m ≠ 0)).image (fun m : ZMod q => m ^ 2)).card =
      (q - 1) / 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  set S : Finset (ZMod q) := Finset.univ.filter (fun m : ZMod q => m ≠ 0)
  set T : Finset (ZMod q) := S.image (fun m : ZMod q => m ^ 2)
  have hfiber : ∀ y ∈ T, (S.filter (fun x => x ^ 2 = y)).card = 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hmS, rfl⟩
    have hm0 : m ≠ 0 := (Finset.mem_filter.mp hmS).2
    have hneg_ne : m ≠ -m := (neg_ne_self_zmod hq hq_odd hm0).symm
    have hset : S.filter (fun x => x ^ 2 = m ^ 2) = {m, -m} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S,
        Finset.mem_univ, true_and]
      constructor
      · intro ⟨_, hxsq⟩
        have hfac : (x - m) * (x + m) = 0 := by
          calc (x - m) * (x + m) = x ^ 2 - m ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr hxsq
        rcases mul_eq_zero.mp hfac with hsub | hadd
        · left; exact sub_eq_zero.mp hsub
        · right; exact eq_neg_of_add_eq_zero_left hadd
      · rintro (rfl | rfl)
        · exact ⟨hm0, rfl⟩
        · exact ⟨neg_ne_zero.mpr hm0, by ring⟩
    rw [hset, Finset.card_pair hneg_ne]
  have hsum : S.card = ∑ y ∈ T, (S.filter (fun x => x ^ 2 = y)).card := by
    simpa [T] using (Finset.card_eq_sum_card_image (fun m : ZMod q => m ^ 2) S)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
  have hScard : S.card = q - 1 := by
    have hS : S = Finset.univ.erase (0 : ZMod q) := by
      ext x
      simp [S]
    rw [hS, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hScard] at hsum
  omega

/-- For every odd prime `q`, the image of `m ↦ 2 * m^2 + 1` over `m ≠ 0` in `ZMod q`
    has cardinality `(q - 1) / 2`. -/
@[ualbf_core_theorem]
theorem card_quadImageNonzero {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    (quadImageNonzero q).card = (q - 1) / 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq_odd
  have hinj : Function.Injective (fun x : ZMod q => 2 * x + 1) := by
    intro a b hab
    have h2 : (2 : ZMod q) * a = (2 : ZMod q) * b := add_right_cancel hab
    exact mul_left_cancel₀ h2ne h2
  have heq : quadImageNonzero q =
      ((Finset.univ.filter (fun m : ZMod q => m ≠ 0)).image (fun m : ZMod q => m ^ 2)).image
        (fun x : ZMod q => 2 * x + 1) := by
    unfold quadImageNonzero
    rw [Finset.image_image]
    rfl
  rw [heq, Finset.card_image_of_injective _ hinj]
  exact card_nonzero_squares_zmod hq hq_odd

/-- `1` is never in `quadImageNonzero q` for an odd prime `q`. -/
theorem one_not_mem_quadImageNonzero {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    (1 : ZMod q) ∉ quadImageNonzero q := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨m, hmS, hmeq⟩
  have hm0 : m ≠ 0 := (Finset.mem_filter.mp hmS).2
  have h2m2 : (2 : ZMod q) * m ^ 2 = 0 := by
    have h1 : (2 : ZMod q) * m ^ 2 + 1 = 0 + 1 := by simpa using hmeq
    exact add_right_cancel h1
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq_odd
  have hm2 : m ^ 2 = 0 := (mul_eq_zero.mp h2m2).resolve_left h2ne
  exact hm0 (mul_self_eq_zero.mp (by simpa [sq] using hm2))

/-- `quadImage q = insert 1 (quadImageNonzero q)`. -/
theorem quadImage_eq_insert_one {q : ℕ} [NeZero q] :
    quadImage q = insert 1 (quadImageNonzero q) := by
  ext y
  simp only [quadImage, quadImageNonzero, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro ⟨m, rfl⟩
    by_cases hm : m = 0
    · left; subst hm; ring
    · right; exact ⟨m, hm, rfl⟩
  · rintro (rfl | ⟨m, _, rfl⟩)
    · exact ⟨0, by ring⟩
    · exact ⟨m, rfl⟩

/-- For every odd prime `q`, the image of `m ↦ 2 * m^2 + 1` in `ZMod q`
    has cardinality `(q + 1) / 2`. -/
@[ualbf_core_theorem]
theorem card_quadImage {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    (quadImage q).card = (q + 1) / 2 := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  rw [quadImage_eq_insert_one, Finset.card_insert_of_notMem (one_not_mem_quadImageNonzero hq hq_odd),
    card_quadImageNonzero hq hq_odd]
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso
      have h2dvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2dvd
      exact hq_odd this.symm
    · exact h1
  have hge3 : 3 ≤ q := by
    have := hq.two_le
    omega
  omega

/-! ### Part 2: `ℕ`-Residue Counterparts on `Finset.range q` -/

private lemma quadResidues_eq_image_val {q : ℕ} [NeZero q] :
    quadResidues q = (quadImage q).image ZMod.val := by
  ext r
  simp only [quadResidues, quadImage, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, _, rfl⟩
    refine ⟨2 * (m : ZMod q) ^ 2 + 1, ⟨(m : ZMod q), rfl⟩, ?_⟩
    have hcast : ((2 * m ^ 2 + 1 : ℕ) : ZMod q) = 2 * (m : ZMod q) ^ 2 + 1 := by
      push_cast; rfl
    rw [← hcast, ZMod.val_natCast]
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨m.val, ZMod.val_lt m, ?_⟩
    have hcast : ((2 * m.val ^ 2 + 1 : ℕ) : ZMod q) = 2 * m ^ 2 + 1 := by
      push_cast; simp
    rw [← hcast, ZMod.val_natCast]

private lemma quadResiduesNonzero_eq_image_val {q : ℕ} [NeZero q] :
    quadResiduesNonzero q = (quadImageNonzero q).image ZMod.val := by
  ext r
  simp only [quadResiduesNonzero, quadImageNonzero, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, ⟨hm_lt, hm_ne⟩, rfl⟩
    have hm_zmod : (m : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ m := (ZMod.natCast_eq_zero_iff m q).mp h0
      have h0' : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hm_lt
      exact hm_ne h0'
    refine ⟨2 * (m : ZMod q) ^ 2 + 1, ⟨(m : ZMod q), hm_zmod, rfl⟩, ?_⟩
    have hcast : ((2 * m ^ 2 + 1 : ℕ) : ZMod q) = 2 * (m : ZMod q) ^ 2 + 1 := by
      push_cast; rfl
    rw [← hcast, ZMod.val_natCast]
  · rintro ⟨_, ⟨m, hm_ne, rfl⟩, rfl⟩
    have hval_ne : m.val ≠ 0 := by
      intro h0
      apply hm_ne
      rw [← ZMod.natCast_zmod_val m, h0, Nat.cast_zero]
    refine ⟨m.val, ⟨ZMod.val_lt m, hval_ne⟩, ?_⟩
    have hcast : ((2 * m.val ^ 2 + 1 : ℕ) : ZMod q) = 2 * m ^ 2 + 1 := by
      push_cast; simp
    rw [← hcast, ZMod.val_natCast]

/-- Exact cardinality of `quadResidues q` is `(q + 1) / 2` for every odd prime `q`. -/
@[ualbf_core_theorem]
theorem card_quadResidues {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    (quadResidues q).card = (q + 1) / 2 := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  rw [quadResidues_eq_image_val, Finset.card_image_of_injective _ (ZMod.val_injective q)]
  exact card_quadImage hq hq_odd

/-- Exact cardinality of `quadResiduesNonzero q` is `(q - 1) / 2` for every odd prime `q`. -/
@[ualbf_core_theorem]
theorem card_quadResiduesNonzero {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    (quadResiduesNonzero q).card = (q - 1) / 2 := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  rw [quadResiduesNonzero_eq_image_val, Finset.card_image_of_injective _ (ZMod.val_injective q)]
  exact card_quadImageNonzero hq hq_odd

/-- Every element of `quadResiduesNonzero q` is strictly less than `q` (for `q > 0`). -/
theorem mem_quadResiduesNonzero_lt {q r : ℕ} (hq : 0 < q) (hr : r ∈ quadResiduesNonzero q) :
    r < q := by
  rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩
  exact Nat.mod_lt _ hq

/-- `1 ∉ quadResiduesNonzero q` for every odd prime `q`. -/
theorem one_not_mem_quadResiduesNonzero {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    1 ∉ quadResiduesNonzero q := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  rw [quadResiduesNonzero_eq_image_val]
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨x, hx, hval⟩
  have hx1 : x = 1 := by
    apply ZMod.val_injective
    rw [hval, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hq.one_lt]
  subst hx1
  exact one_not_mem_quadImageNonzero hq hq_odd hx

/-- For any `m : ℕ` and `q > 0`, `(2 * m^2 + 1) % q ∈ quadResidues q`. -/
theorem two_mul_sq_add_one_mod_mem_quadResidues {q m : ℕ} (hq : 0 < q) :
    (2 * m ^ 2 + 1) % q ∈ quadResidues q := by
  refine Finset.mem_image.mpr ⟨m % q, Finset.mem_range.mpr (Nat.mod_lt m hq), ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  simp

/-- For any `m : ℕ` and `q > 0` with `¬ (q ∣ m)`, `(2 * m^2 + 1) % q ∈ quadResiduesNonzero q`. -/
theorem two_mul_sq_add_one_mod_mem_quadResiduesNonzero {q m : ℕ} (hq : 0 < q) (hndvd : ¬ (q ∣ m)) :
    (2 * m ^ 2 + 1) % q ∈ quadResiduesNonzero q := by
  have hmod_ne : m % q ≠ 0 := by
    intro h0
    exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  refine Finset.mem_image.mpr
    ⟨m % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hq), hmod_ne⟩, ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  simp

/-! ### Part 3: Closed-Form Prime-Power Lifted Survival Cardinality -/

/-- Exact count of residues `r < a * b` whose remainder modulo `a` lies in `S ⊆ Finset.range a`. -/
theorem card_range_mul_filter_mod {a b : ℕ} (ha : 0 < a) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s < a) :
    ((Finset.range (a * b)).filter (fun r => r % a ∈ S)).card = S.card * b := by
  have hbij :
      ((Finset.range (a * b)).filter (fun r => r % a ∈ S)).card =
        (S ×ˢ Finset.range b).card := by
    refine Finset.card_bij (fun r _ => (r % a, r / a)) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_mem⟩
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨hr_mem, ?_⟩
      rw [Finset.mem_range] at hr_lt
      exact Nat.div_lt_of_lt_mul hr_lt
    · intro r₁ _ r₂ _ h
      have hmod : r₁ % a = r₂ % a := congrArg Prod.fst h
      have hdiv : r₁ / a = r₂ / a := congrArg Prod.snd h
      rw [← Nat.div_add_mod r₁ a, ← Nat.div_add_mod r₂ a, hdiv, hmod]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hs, hq⟩
      rw [Finset.mem_range] at hq
      have hslt : p.1 < a := hS p.1 hs
      refine ⟨a * p.2 + p.1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have h1 : a * (p.2 + 1) ≤ a * b := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hq)
          have h2 : a * p.2 + p.1 < a * p.2 + a := Nat.add_lt_add_left hslt (a * p.2)
          have h3 : a * p.2 + a = a * (p.2 + 1) := by ring
          omega
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hslt]
          exact hs
      · ext
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hslt]
        · dsimp only
          rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hslt, add_zero]
  rw [hbij, Finset.card_product, Finset.card_range]

/-- Generalized closed-form cardinality of lifted prime-power survival sets modulo `p^e`:
    for any odd prime `p` and `1 ≤ f ≤ e`, the set
    `{r < p^e | r % p^f = 1 ∨ r % p ∈ quadResiduesNonzero p}`
    has exact cardinality `p^(e - f) + ((p - 1) / 2) * p^(e - 1)`. -/
@[ualbf_core_theorem]
theorem card_lifted_prime_pow_survival_gen {p e f : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (hf : 1 ≤ f) (hfe : f ≤ e) :
    ((Finset.range (p ^ e)).filter
      (fun r => r % p ^ f = 1 ∨ r % p ∈ quadResiduesNonzero p)).card =
      p ^ (e - f) + ((p - 1) / 2) * p ^ (e - 1) := by
  set A := (Finset.range (p ^ e)).filter (fun r => r % p ^ f = 1)
  set B := (Finset.range (p ^ e)).filter (fun r => r % p ∈ quadResiduesNonzero p)
  have hunion : (Finset.range (p ^ e)).filter
      (fun r => r % p ^ f = 1 ∨ r % p ∈ quadResiduesNonzero p) = A ∪ B := by
    ext r
    simp [A, B, Finset.mem_filter, Finset.mem_union, and_or_left]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    have h1 : r % p ^ f = 1 := (Finset.mem_filter.mp hrA).2
    have h2 : r % p ∈ quadResiduesNonzero p := (Finset.mem_filter.mp hrB).2
    have hpdvd : p ∣ p ^ f := dvd_pow_self p (by omega)
    have hmodp : r % p = 1 := by
      calc r % p = (r % p ^ f) % p := (Nat.mod_mod_of_dvd r hpdvd).symm
        _ = 1 % p := by rw [h1]
        _ = 1 := Nat.mod_eq_of_lt hp.one_lt
    rw [hmodp] at h2
    exact one_not_mem_quadResiduesNonzero hp hp_odd h2
  have hAcard : A.card = p ^ (e - f) := by
    have hpow : p ^ e = p ^ f * p ^ (e - f) := by
      rw [← pow_add, Nat.add_sub_of_le hfe]
    have h1lt : 1 < p ^ f := one_lt_pow₀ hp.one_lt (by omega)
    have hA_eq : A = (Finset.range (p ^ f * p ^ (e - f))).filter
        (fun r => r % p ^ f ∈ ({1} : Finset ℕ)) := by
      ext r
      simp [A, hpow]
    rw [hA_eq, card_range_mul_filter_mod (Nat.pow_pos hp.pos) {1} (by simp [h1lt]),
      Finset.card_singleton, one_mul]
  have hBcard : B.card = ((p - 1) / 2) * p ^ (e - 1) := by
    have he1 : 1 ≤ e := le_trans hf hfe
    have hpow : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
    have hB_eq : B = (Finset.range (p * p ^ (e - 1))).filter
        (fun r => r % p ∈ quadResiduesNonzero p) := by
      ext r
      simp [B, hpow]
    rw [hB_eq, card_range_mul_filter_mod hp.pos (quadResiduesNonzero p)
      (fun s hs => mem_quadResiduesNonzero_lt hp.pos hs),
      card_quadResiduesNonzero hp hp_odd]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]

/-- Closed-form cardinality of lifted prime-power survival sets modulo `p^e`:
    for any odd prime `p` and `e ≥ 1`, the set
    `{r < p^e | r = 1 ∨ r % p ∈ quadResiduesNonzero p}`
    has exact cardinality `1 + ((p - 1) / 2) * p^(e - 1)`. -/
@[ualbf_core_theorem]
theorem card_lifted_prime_pow_survival {p e : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (he : 1 ≤ e) :
    ((Finset.range (p ^ e)).filter
      (fun r => r = 1 ∨ r % p ∈ quadResiduesNonzero p)).card =
      1 + ((p - 1) / 2) * p ^ (e - 1) := by
  have hgen := card_lifted_prime_pow_survival_gen hp hp_odd he (le_refl e)
  simp only [Nat.sub_self, pow_zero] at hgen
  have heq :
      (Finset.range (p ^ e)).filter (fun r => r = 1 ∨ r % p ∈ quadResiduesNonzero p) =
      (Finset.range (p ^ e)).filter (fun r => r % p ^ e = 1 ∨ r % p ∈ quadResiduesNonzero p) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, h | h⟩
      · exact ⟨hr, Or.inl (by rw [Nat.mod_eq_of_lt hr, h])⟩
      · exact ⟨hr, Or.inr h⟩
    · rintro ⟨hr, h | h⟩
      · exact ⟨hr, Or.inl (by rwa [Nat.mod_eq_of_lt hr] at h)⟩
      · exact ⟨hr, Or.inr h⟩
  rw [heq, hgen]

/-! ### Part 4: Chinese Remainder Theorem Joint Survival Cardinality -/

/-- For coprime positive moduli `a, b` and predicates `P₁, Q₁` (disjoint on `Finset.range a`)
    and `P₂, Q₂`, the joint survival set on `Finset.range (a * b)` defined by
    `(P₁ (r % a) ∧ P₂ (r % b)) ∨ (Q₁ (r % a) ∧ Q₂ (r % b))`
    has exact cardinality
    `card(P₁) * card(P₂) + card(Q₁) * card(Q₂)`. -/
@[ualbf_core_theorem]
theorem card_crt_disjoint_union_survival {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (P₁ Q₁ P₂ Q₂ : ℕ → Prop)
    [DecidablePred P₁] [DecidablePred Q₁] [DecidablePred P₂] [DecidablePred Q₂]
    (hdisj : ∀ x < a, ¬ (P₁ x ∧ Q₁ x)) :
    ((Finset.range (a * b)).filter
      (fun r => (P₁ (r % a) ∧ P₂ (r % b)) ∨ (Q₁ (r % a) ∧ Q₂ (r % b)))).card =
      ((Finset.range a).filter P₁).card * ((Finset.range b).filter P₂).card +
        ((Finset.range a).filter Q₁).card * ((Finset.range b).filter Q₂).card := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  set S₁ := ((Finset.range a).filter P₁) ×ˢ ((Finset.range b).filter P₂)
  set S₂ := ((Finset.range a).filter Q₁) ×ˢ ((Finset.range b).filter Q₂)
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_product.mp hp1 with ⟨hpa1, _⟩
    rcases Finset.mem_product.mp hp2 with ⟨hqa1, _⟩
    rcases Finset.mem_filter.mp hpa1 with ⟨hlt, hP⟩
    rcases Finset.mem_filter.mp hqa1 with ⟨_, hQ⟩
    exact hdisj p.1 (Finset.mem_range.mp hlt) ⟨hP, hQ⟩
  have hbij :
      ((Finset.range (a * b)).filter
        (fun r => (P₁ (r % a) ∧ P₂ (r % b)) ∨ (Q₁ (r % a) ∧ Q₂ (r % b)))).card =
      (S₁ ∪ S₂).card := by
    refine Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hcond⟩
      rw [Finset.mem_union]
      rcases hcond with ⟨hP1, hP2⟩ | ⟨hQ1, hQ2⟩
      · left
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r ha), hP1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hb), hP2⟩⟩
      · right
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r ha), hQ1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hb), hQ2⟩⟩
    · intro r₁ hr₁ r₂ hr₂ h
      have hr₁_lt : r₁ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have hr₂_lt : r₂ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hmod_a : r₁ ≡ r₂ [MOD a] := congrArg Prod.fst h
      have hmod_b : r₁ ≡ r₂ [MOD b] := congrArg Prod.snd h
      have hmod_ab : r₁ ≡ r₂ [MOD a * b] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_a, hmod_b⟩
      change r₁ % (a * b) = r₂ % (a * b) at hmod_ab
      rwa [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hmod_ab
    · intro p hp
      have hp_lt : p.1 < a ∧ p.2 < b := by
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · rcases Finset.mem_product.mp hp1 with ⟨h1, h2⟩
          exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp h1).1,
                 Finset.mem_range.mp (Finset.mem_filter.mp h2).1⟩
        · rcases Finset.mem_product.mp hp2 with ⟨h1, h2⟩
          exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp h1).1,
                 Finset.mem_range.mp (Finset.mem_filter.mp h2).1⟩
      let crt := Nat.chineseRemainder hcop p.1 p.2
      refine ⟨crt.val % (a * b), ?_, ?_⟩
      · have hcrt_a : (crt.val % (a * b)) % a = p.1 := by
          rw [Nat.mod_mod_of_dvd crt.val (dvd_mul_right a b)]
          exact Eq.trans crt.property.1 (Nat.mod_eq_of_lt hp_lt.1)
        have hcrt_b : (crt.val % (a * b)) % b = p.2 := by
          rw [Nat.mod_mod_of_dvd crt.val (dvd_mul_left b a)]
          exact Eq.trans crt.property.2 (Nat.mod_eq_of_lt hp_lt.2)
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (Nat.mul_pos ha hb), ?_⟩
        rw [hcrt_a, hcrt_b]
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · left
          rcases Finset.mem_product.mp hp1 with ⟨h1, h2⟩
          exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · right
          rcases Finset.mem_product.mp hp2 with ⟨h1, h2⟩
          exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      · ext
        · dsimp only
          rw [Nat.mod_mod_of_dvd crt.val (dvd_mul_right a b)]
          exact Eq.trans crt.property.1 (Nat.mod_eq_of_lt hp_lt.1)
        · dsimp only
          rw [Nat.mod_mod_of_dvd crt.val (dvd_mul_left b a)]
          exact Eq.trans crt.property.2 (Nat.mod_eq_of_lt hp_lt.2)
  rw [hbij, Finset.card_union_of_disjoint hSdisj, Finset.card_product, Finset.card_product]

end NumberTheory.QuadraticObstruction
