import Quasiperfect.Kernel.Div3Omega8Verifier.Tree

namespace UALBF.QPN.Div3Omega8

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.TouchardQPN
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.HagisCohen
open UALBF.QPN.SmoothnessBound
open UALBF.QPN.AbundancyBound
open UALBF.QPN.SieveSoundness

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

/-- Positive test: `omegaCeiling` refutes a 1-prime state with `lDen ≥ omegaUpperBound 1 = 16`. -/
theorem test_omegaCeiling_accepts :
    checkLeaf .omegaCeiling
      { entries := [{ p := 3, e := 4, fixed := true }]
        lastP := 3
        rem := 0 } = true := by
  decide

/-- Negative test: `omegaCeiling` rejects a 1-prime state with `lDen = 9 < omegaUpperBound 1 = 16`. -/
theorem test_omegaCeiling_rejects_small :
    checkLeaf .omegaCeiling
      { entries := [{ p := 3, e := 2, fixed := true }]
        lastP := 3
        rem := 0 } = false := by
  decide

/-- Positive test: `cofactorPowDvd` refutes `{3^2, 5^2}` since `9 ∤ (σ(25) + 3 - 1) = 33`. -/
theorem test_cofactorPowDvd_accepts :
    checkLeaf (.cofactorPowDvd 0)
      { entries := [{ p := 3, e := 2, fixed := true }, { p := 5, e := 2, fixed := true }]
        lastP := 5
        rem := 0 } = true := by
  decide

/-- Negative test: `cofactorPowDvd` rejects states with `rem ≠ 0` or unfixed entries. -/
theorem test_cofactorPowDvd_rejects_incomplete :
    checkLeaf (.cofactorPowDvd 0)
      { entries := [{ p := 3, e := 2, fixed := true }, { p := 5, e := 2, fixed := true }]
        lastP := 5
        rem := 1 } = false ∧
    checkLeaf (.cofactorPowDvd 0)
      { entries := [{ p := 3, e := 2, fixed := true }, { p := 5, e := 2, fixed := false }]
        lastP := 5
        rem := 0 } = false := by
  decide

/-- Positive test: prefix-aware `omegaCeiling` closes a `k = 7, m = 1` branch whose `lDen`
    exceeds `omegaUpperBoundAuxCore 1 A` (far below the prefix-blind `omegaUpperBound 7`). -/
theorem test_prefixAware_omegaCeiling_accepts :
    checkLeaf .omegaCeiling
      { entries :=
          [{ p := 19, e := 20, fixed := false }, { p := 17, e := 2, fixed := true },
           { p := 13, e := 6, fixed := true }, { p := 11, e := 4, fixed := true },
           { p := 7, e := 4, fixed := true }, { p := 5, e := 6, fixed := true },
           { p := 3, e := 4, fixed := true }]
        lastP := 19
        rem := 0 } = true := by
  decide

/-- Negative test: prefix-aware `omegaCeiling` rejects when `lDen < omegaUpperBoundAuxCore 1 A`. -/
theorem test_prefixAware_omegaCeiling_rejects_below :
    checkLeaf .omegaCeiling
      { entries :=
          [{ p := 19, e := 18, fixed := false }, { p := 17, e := 2, fixed := true },
           { p := 13, e := 6, fixed := true }, { p := 11, e := 4, fixed := true },
           { p := 7, e := 4, fixed := true }, { p := 5, e := 6, fixed := true },
           { p := 3, e := 4, fixed := true }]
        lastP := 19
        rem := 0 } = false := by
  decide

/-- Positive test: partial-prefix `cofactorPowDvd` closes a `rem = 1` state when
    `(2 * p^e - p)^2 ≥ p^2 + 8 * omegaUpperBoundAuxCore m' A'`. -/
theorem test_partialPrefix_cofactorPowDvd_accepts :
    checkLeaf (.cofactorPowDvd 0)
      { entries := [{ p := 5, e := 30, fixed := true }, { p := 3, e := 4, fixed := true }]
        lastP := 5
        rem := 1 } = true := by
  decide

/-- Negative test: partial-prefix `cofactorPowDvd` rejects when the target entry is unfixed. -/
theorem test_partialPrefix_cofactorPowDvd_rejects_unfixed :
    checkLeaf (.cofactorPowDvd 0)
      { entries := [{ p := 5, e := 30, fixed := false }, { p := 3, e := 4, fixed := true }]
        lastP := 5
        rem := 1 } = false := by
  decide

/-- Positive test: direct `m = 2` partial-prefix `cofactorPowDvd` closes `5^12 ‖ N, 3^4 ‖ N`
    with `rem = 1` (`m' = 2`, `A' = 81`, `σ(A') = 121`, `g = 41`), strictly tighter
    than the recursive `m = 2` bound which required `e ≥ 18`. -/
theorem test_gapPreserving_partialPrefix_cofactorPowDvd_5_12_accepts :
    checkLeaf (.cofactorPowDvd 0)
      { entries := [{ p := 5, e := 12, fixed := true }, { p := 3, e := 4, fixed := true }]
        lastP := 5
        rem := 1 } = true := by
  decide

/-- Positive test: gap-preserving partial-prefix `cofactorPowDvd` closes `5^18 ‖ N, 3^4 ‖ N`
    with `rem = 1`. -/
theorem test_gapPreserving_partialPrefix_cofactorPowDvd_5_18_accepts :
    checkLeaf (.cofactorPowDvd 0)
      { entries := [{ p := 5, e := 18, fixed := true }, { p := 3, e := 4, fixed := true }]
        lastP := 5
        rem := 1 } = true := by
  decide

/-- Negative test: direct `m = 2` partial-prefix `cofactorPowDvd` rejects `5^10 ‖ N, 3^4 ‖ N`
    with `rem = 1`. -/
theorem test_gapPreserving_partialPrefix_cofactorPowDvd_5_10_rejects :
    checkLeaf (.cofactorPowDvd 0)
      { entries := [{ p := 5, e := 10, fixed := true }, { p := 3, e := 4, fixed := true }]
        lastP := 5
        rem := 1 } = false := by
  decide

/-- Positive test: direct `m = 2` `omegaCeiling` closes `3^4 * 5^6 ‖ N, 7^42 ∣ N`
    with `rem = 1` (`lDen ≈ 3.95 × 10^41 ≥ omegaUpperBoundAuxCore 2 1265625 2363251 ≈ 9.07 × 10^40`,
    vs recursive `≈ 4.0 × 10^60` which required `7^72`). -/
theorem test_gapPreserving_m2_omegaCeiling_3_4_5_6_accepts :
    checkLeaf .omegaCeiling
      { entries :=
          [{ p := 7, e := 42, fixed := false }, { p := 5, e := 6, fixed := true },
           { p := 3, e := 4, fixed := true }]
        lastP := 7
        rem := 1 } = true := by
  decide

/-- Negative test: direct `m = 2` `omegaCeiling` rejects `3^4 * 5^6 ‖ N, 7^40 ∣ N`
    with `rem = 1` (`lDen ≈ 8.06 × 10^39 < 9.07 × 10^40`). -/
theorem test_gapPreserving_m2_omegaCeiling_3_4_5_6_rejects :
    checkLeaf .omegaCeiling
      { entries :=
          [{ p := 7, e := 40, fixed := false }, { p := 5, e := 6, fixed := true },
           { p := 3, e := 4, fixed := true }]
        lastP := 7
        rem := 1 } = false := by
  decide

end UALBF.QPN.Div3Omega8
