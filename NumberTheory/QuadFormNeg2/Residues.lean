import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import NumberTheory.Attributes
import NumberTheory.QuadFormNeg2.Hensel

/-!
# Exact Global & Multiplier Residue Counts for `2r² + 1`

Layer 1 general number-theory module with ZERO `IsQuasiperfect` hypotheses and
ZERO imports from `Quasiperfect.*`:

- `quadFormNeg2MultiplierResidues`: the finite set `{r < D | D ∣ 2(m₀ r)² + 1}`.
- `card_quadFormNeg2Residues_mul`: CRT multiplicativity for coprime moduli.
- `card_quadFormNeg2Residues_eq`: exact closed-form global residue count
  `2 ^ D.primeFactors.card` when every `q ∈ D.primeFactors` satisfies `q % 8 = 1 ∨ 3`,
  and `0` otherwise, for all odd `D`.
- `card_quadFormNeg2MultiplierResidues_eq`: multiplier bijection when `Nat.Coprime m₀ D`.
- `card_quadFormNeg2MultiplierResidues_eq_exact`: exact closed-form multiplier residue count.
- `card_quadFormNeg2Residues_le_two_pow_omega` and
  `card_quadFormNeg2MultiplierResidues_le_two_pow_omega`: upper-bound corollaries.
-/

namespace NumberTheory.QuadFormNeg2

/-- The finite set of multiplier residues `r < D` satisfying `D ∣ 2(m₀ r)² + 1`. -/
def quadFormNeg2MultiplierResidues (m₀ D : ℕ) : Finset ℕ :=
  (Finset.range D).filter (fun r => D ∣ 2 * (m₀ * r) ^ 2 + 1)

private lemma dvd_two_mul_sq_add_one_iff_mod {D m : ℕ} :
    D ∣ 2 * m ^ 2 + 1 ↔ D ∣ 2 * (m % D) ^ 2 + 1 := by
  have hmod : (2 * m ^ 2 + 1) % D = (2 * (m % D) ^ 2 + 1) % D := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    simp
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]

/-- If `D > 0` and `D ∣ 2m² + 1`, then `m % D ∈ quadFormNeg2Residues D`. -/
@[ualbf_core_theorem]
theorem mem_quadFormNeg2Residues_of_dvd {D m : ℕ} (hD : 0 < D) (hdvd : D ∣ 2 * m ^ 2 + 1) :
    m % D ∈ quadFormNeg2Residues D := by
  rw [quadFormNeg2Residues, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.mod_lt m hD, dvd_two_mul_sq_add_one_iff_mod.mp hdvd⟩

/-- If `D > 0` and `D ∣ 2(m₀ m₁)² + 1`, then `m₁ % D ∈ quadFormNeg2MultiplierResidues m₀ D`. -/
@[ualbf_core_theorem]
theorem mem_quadFormNeg2MultiplierResidues_of_dvd {D m₀ m₁ : ℕ} (hD : 0 < D)
    (hdvd : D ∣ 2 * (m₀ * m₁) ^ 2 + 1) :
    m₁ % D ∈ quadFormNeg2MultiplierResidues m₀ D := by
  rw [quadFormNeg2MultiplierResidues, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt m₁ hD, ?_⟩
  have hmod : (2 * (m₀ * m₁) ^ 2 + 1) % D = (2 * (m₀ * (m₁ % D)) ^ 2 + 1) % D := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mul_mod m₀ m₁]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mul_mod m₀ (m₁ % D)]
    simp
  rw [Nat.dvd_iff_mod_eq_zero, ← hmod, ← Nat.dvd_iff_mod_eq_zero]
  exact hdvd

/-- Chinese Remainder Theorem multiplicativity for `quadFormNeg2Residues`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2Residues_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (quadFormNeg2Residues (a * b)).card =
      (quadFormNeg2Residues a).card * (quadFormNeg2Residues b).card := by
  have hbij : (quadFormNeg2Residues (a * b)).card =
      (quadFormNeg2Residues a ×ˢ quadFormNeg2Residues b).card := by
    refine Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_
    · intro r hr
      have hdvd : a * b ∣ 2 * r ^ 2 + 1 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_product.mpr
        ⟨mem_quadFormNeg2Residues_of_dvd ha (dvd_trans (dvd_mul_right a b) hdvd),
         mem_quadFormNeg2Residues_of_dvd hb (dvd_trans (dvd_mul_left b a) hdvd)⟩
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
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hp1_lt : p.1 < a := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
      have hp2_lt : p.2 < b := Finset.mem_range.mp (Finset.mem_filter.mp hp2).1
      have hp1_dvd : a ∣ 2 * p.1 ^ 2 + 1 := (Finset.mem_filter.mp hp1).2
      have hp2_dvd : b ∣ 2 * p.2 ^ 2 + 1 := (Finset.mem_filter.mp hp2).2
      let crt := Nat.chineseRemainder hcop p.1 p.2
      set x := crt.val % (a * b)
      have hx_a : x % a = p.1 := by
        rw [Nat.mod_mod_of_dvd crt.val (dvd_mul_right a b)]
        exact Eq.trans crt.property.1 (Nat.mod_eq_of_lt hp1_lt)
      have hx_b : x % b = p.2 := by
        rw [Nat.mod_mod_of_dvd crt.val (dvd_mul_left b a)]
        exact Eq.trans crt.property.2 (Nat.mod_eq_of_lt hp2_lt)
      refine ⟨x, ?_, ?_⟩
      · rw [quadFormNeg2Residues, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (Nat.mul_pos ha hb), ?_⟩
        apply hcop.mul_dvd_of_dvd_of_dvd
        · exact dvd_two_mul_sq_add_one_iff_mod.mpr (hx_a ▸ hp1_dvd)
        · exact dvd_two_mul_sq_add_one_iff_mod.mpr (hx_b ▸ hp2_dvd)
      · exact Prod.ext hx_a hx_b
  rw [hbij, Finset.card_product]

/-- Exact global norm-split residue count: for every odd `D : ℕ`, the set of residues
    `r < D` satisfying `D ∣ 2r² + 1` has cardinality `2 ^ ω(D)` when every prime factor
    `q ∈ D.primeFactors` satisfies `q % 8 = 1 ∨ q % 8 = 3`, and `0` otherwise. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2Residues_eq :
    ∀ D : ℕ, Odd D →
      (quadFormNeg2Residues D).card =
        if ∀ q ∈ D.primeFactors, q % 8 = 1 ∨ q % 8 = 3
        then 2 ^ D.primeFactors.card else 0 := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro hodd
    have hD_pos : 0 < D := by rcases hodd with ⟨k, rfl⟩; omega
    by_cases hD1 : D = 1
    · subst hD1
      have h1 : quadFormNeg2Residues 1 = {0} := by decide
      rw [h1]
      simp
    · set p := D.minFac
      have hp : p.Prime := Nat.minFac_prime hD1
      have hp_dvd : p ∣ D := Nat.minFac_dvd D
      have hp_odd : p ≠ 2 := by
        intro hp2
        rw [hp2] at hp_dvd
        rcases hodd with ⟨k, hk⟩
        rcases hp_dvd with ⟨c, hc⟩
        omega
      set e := D.factorization p
      have he_pos : 1 ≤ e := by
        have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hD_pos.ne'⟩
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
      set D' := D / p ^ e
      have hpe_dvd : p ^ e ∣ D := Nat.ordProj_dvd D p
      have hD_eq : D = p ^ e * D' := (Nat.mul_div_cancel' hpe_dvd).symm
      have hD'_pos : 0 < D' := Nat.div_pos (Nat.le_of_dvd hD_pos hpe_dvd) (Nat.pow_pos hp.pos)
      have hndvd_p : ¬ (p ∣ D') := by
        intro hpd'
        have hpow1 : p ^ (e + 1) ∣ D := by
          rw [hD_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ e) hpd'
        have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hD_pos.ne').mp hpow1
        omega
      have hcop : Nat.Coprime (p ^ e) D' := (hp.coprime_iff_not_dvd.mpr hndvd_p).pow_left e
      have hodd' : Odd D' := by
        rcases Nat.even_or_odd D' with ⟨c, hc⟩ | hodd'
        · exfalso
          have h2 : 2 ∣ D' := ⟨c, by omega⟩
          have h2D : 2 ∣ D := dvd_trans h2 ⟨p ^ e, by rw [hD_eq, mul_comm]⟩
          rcases hodd with ⟨k, hk⟩
          rcases h2D with ⟨t, ht⟩
          omega
        · exact hodd'
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hD'_lt : D' < D := by
        calc D' = 1 * D' := (one_mul D').symm
          _ < p ^ e * D' := Nat.mul_lt_mul_of_pos_right hpe_gt1 hD'_pos
          _ = D := hD_eq.symm
      have hp_not_mem : p ∉ D'.primeFactors := fun hmem =>
        hndvd_p (Nat.mem_primeFactors.mp hmem).2.1
      have hpf_insert : D.primeFactors = insert p D'.primeFactors := by
        have hpf_eq : D.primeFactors = (p ^ e).primeFactors ∪ D'.primeFactors := by
          rw [hD_eq, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hD'_pos.ne']
        have hpf_pe : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
        rw [hpf_eq, hpf_pe, Finset.singleton_union]
      have hcard_pf : D.primeFactors.card = D'.primeFactors.card + 1 := by
        rw [hpf_insert, Finset.card_insert_of_notMem hp_not_mem]
      have hcond_iff :
          (∀ q ∈ D.primeFactors, q % 8 = 1 ∨ q % 8 = 3) ↔
            (p % 8 = 1 ∨ p % 8 = 3) ∧ (∀ q ∈ D'.primeFactors, q % 8 = 1 ∨ q % 8 = 3) := by
        rw [hpf_insert]
        exact Finset.forall_mem_insert _ _ _
      have hmul : (quadFormNeg2Residues D).card =
          (quadFormNeg2Residues (p ^ e)).card * (quadFormNeg2Residues D').card := by
        conv_lhs => rw [hD_eq]
        exact card_quadFormNeg2Residues_mul (Nat.pow_pos hp.pos) hD'_pos hcop
      rw [hmul, card_quadFormNeg2Residues_prime_pow hp hp_odd he_pos, ih D' hD'_lt hodd']
      by_cases hp_ok : p % 8 = 1 ∨ p % 8 = 3
      · by_cases hD'_ok : ∀ q ∈ D'.primeFactors, q % 8 = 1 ∨ q % 8 = 3
        · have hD_ok : ∀ q ∈ D.primeFactors, q % 8 = 1 ∨ q % 8 = 3 :=
            hcond_iff.mpr ⟨hp_ok, hD'_ok⟩
          rw [if_pos hp_ok, if_pos hD'_ok, if_pos hD_ok, hcard_pf, pow_succ']
        · have hD_not : ¬ (∀ q ∈ D.primeFactors, q % 8 = 1 ∨ q % 8 = 3) := fun h =>
            hD'_ok (hcond_iff.mp h).2
          rw [if_pos hp_ok, if_neg hD'_ok, if_neg hD_not, mul_zero]
      · have hD_not : ¬ (∀ q ∈ D.primeFactors, q % 8 = 1 ∨ q % 8 = 3) := fun h =>
          hp_ok (hcond_iff.mp h).1
        rw [if_neg hp_ok, if_neg hD_not, zero_mul]

/-- Global norm-split residue pinning bound: for every odd `D : ℕ`, the set of residues
    `r < D` satisfying `D ∣ 2r² + 1` has cardinality at most `2 ^ ω(D)`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2Residues_le_two_pow_omega :
    ∀ D : ℕ, Odd D → (quadFormNeg2Residues D).card ≤ 2 ^ D.primeFactors.card := by
  intro D hodd
  rw [card_quadFormNeg2Residues_eq D hodd]
  by_cases h : ∀ q ∈ D.primeFactors, q % 8 = 1 ∨ q % 8 = 3
  · rw [if_pos h]
  · rw [if_neg h]
    exact Nat.zero_le _

/-- When `Nat.Coprime m₀ D` and `D > 0`, multiplying by `m₀` mod `D` bijects
    `quadFormNeg2MultiplierResidues m₀ D` onto `quadFormNeg2Residues D`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2MultiplierResidues_eq {m₀ D : ℕ} (hD : 0 < D) (hcop : Nat.Coprime m₀ D) :
    (quadFormNeg2MultiplierResidues m₀ D).card = (quadFormNeg2Residues D).card := by
  haveI : NeZero D := ⟨hD.ne'⟩
  refine Finset.card_bij (fun r _ => (m₀ * r) % D) ?_ ?_ ?_
  · intro r hr
    exact mem_quadFormNeg2Residues_of_dvd hD (Finset.mem_filter.mp hr).2
  · intro r₁ hr₁ r₂ hr₂ h
    have hr₁_lt : r₁ < D := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < D := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hmod : m₀ * r₁ ≡ m₀ * r₂ [MOD D] := h
    have hcancel : r₁ ≡ r₂ [MOD D] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    change r₁ % D = r₂ % D at hcancel
    rwa [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hcancel
  · intro s hs
    have hs_lt : s < D := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hs_dvd : D ∣ 2 * s ^ 2 + 1 := (Finset.mem_filter.mp hs).2
    let inv : ZMod D := (m₀ : ZMod D)⁻¹
    let r := (inv * (s : ZMod D)).val
    have hr_lt : r < D := ZMod.val_lt _
    have hu : IsUnit (m₀ : ZMod D) := (ZMod.isUnit_iff_coprime m₀ D).mpr hcop
    have hmr_zmod : ((m₀ * r : ℕ) : ZMod D) = (s : ZMod D) := by
      push_cast
      rw [show (r : ZMod D) = inv * (s : ZMod D) from ZMod.natCast_zmod_val _]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
    have hmr_mod : (m₀ * r) % D = s := by
      have hval := congr_arg ZMod.val hmr_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt] at hval
      exact hval
    refine ⟨r, ?_, hmr_mod⟩
    rw [quadFormNeg2MultiplierResidues, Finset.mem_filter, Finset.mem_range]
    exact ⟨hr_lt, dvd_two_mul_sq_add_one_iff_mod.mpr (hmr_mod ▸ hs_dvd)⟩

/-- Exact norm-split multiplier residue count: for any odd `D` coprime to `m₀`, the set of
    multiplier residues `r < D` solving `D ∣ 2(m₀ r)² + 1` has cardinality `2 ^ ω(D)` when
    every `q ∈ D.primeFactors` satisfies `q % 8 = 1 ∨ q % 8 = 3`, and `0` otherwise. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2MultiplierResidues_eq_exact {m₀ D : ℕ}
    (hodd : Odd D) (hcop : Nat.Coprime m₀ D) :
    (quadFormNeg2MultiplierResidues m₀ D).card =
      if ∀ q ∈ D.primeFactors, q % 8 = 1 ∨ q % 8 = 3
      then 2 ^ D.primeFactors.card else 0 := by
  have hD : 0 < D := by rcases hodd with ⟨k, rfl⟩; omega
  rw [card_quadFormNeg2MultiplierResidues_eq hD hcop]
  exact card_quadFormNeg2Residues_eq D hodd

/-- Norm-split multiplier pinning bound: for any odd `D` coprime to `m₀`, the set of
    multiplier residues `r < D` solving `D ∣ 2(m₀ r)² + 1` has cardinality at most `2 ^ ω(D)`. -/
@[ualbf_core_theorem]
theorem card_quadFormNeg2MultiplierResidues_le_two_pow_omega {m₀ D : ℕ}
    (hodd : Odd D) (hcop : Nat.Coprime m₀ D) :
    (quadFormNeg2MultiplierResidues m₀ D).card ≤ 2 ^ D.primeFactors.card := by
  have hD : 0 < D := by rcases hodd with ⟨k, rfl⟩; omega
  rw [card_quadFormNeg2MultiplierResidues_eq hD hcop]
  exact card_quadFormNeg2Residues_le_two_pow_omega D hodd

/-- Pure lower-bound extraction from pinned multiplier residues: if `D > 0`, `D ∣ 2(m₀ m₁)² + 1`,
    and every residue in `quadFormNeg2MultiplierResidues m₀ D` is at least `rMin`, then
    `rMin ≤ m₁` and `m₀ ^ 2 * rMin ^ 2 ≤ m₀ ^ 2 * m₁ ^ 2`. -/
@[ualbf_core_theorem]
theorem sq_mul_le_of_min_multiplier_residue {D m₀ m₁ rMin : ℕ}
    (hD : 0 < D) (hdvd : D ∣ 2 * (m₀ * m₁) ^ 2 + 1)
    (hmin : ∀ r ∈ quadFormNeg2MultiplierResidues m₀ D, rMin ≤ r) :
    rMin ≤ m₁ ∧ m₀ ^ 2 * rMin ^ 2 ≤ m₀ ^ 2 * m₁ ^ 2 := by
  have hmem := mem_quadFormNeg2MultiplierResidues_of_dvd hD hdvd
  have hle_mod : rMin ≤ m₁ % D := hmin (m₁ % D) hmem
  have hle : rMin ≤ m₁ := le_trans hle_mod (Nat.mod_le m₁ D)
  exact ⟨hle, Nat.mul_le_mul_left (m₀ ^ 2) (Nat.pow_le_pow_left hle 2)⟩

end NumberTheory.QuadFormNeg2
