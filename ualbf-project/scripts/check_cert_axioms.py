#!/usr/bin/env python3
"""Verify that pure-kernel certificate soundness and Bound10Cert theorems depend only on standard Lean axioms."""

import pathlib
import re
import subprocess
import sys

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_TOKENS = ("Lean.ofReduceBool", "sorryAx", "native_decide")
CERT_MODULE = "UALBF.Certificate.Bound10Cert"
AUDIT_MODULES = (
    CERT_MODULE,
    "UALBF.Pure.Arithmetic",
    "UALBF.Pure.EulerProduct",
    "UALBF.Pure.MultiplicativeOrder",
    "UALBF.Pure.QuadraticObstruction",
    "UALBF.Pure.DiophantinePower",
    "UALBF.Pure.RationalBounds",
    "UALBF.Pure.ProductMinimization",
    "UALBF.Pure.ABCConjecture",
    "UALBF.QPN.Obstruction",
    "UALBF.QPN.Valuation",
    "UALBF.QPN.ValuationObstruction",
    "UALBF.QPN.ValuationOrderCert",
    "UALBF.QPN.Div3Omega8Verifier",
    "UALBF.QPN.SmoothnessStraddleVerifier",
    "UALBF.QPN.LargestPrimeFactor",
    "UALBF.QPN.SigmaSmoothness139Verifier",
    "UALBF.QPN.SmoothnessBound",
    "UALBF.QPN.PrasadSunitha",
    "UALBF.QPN.BaselineLowerBound",
    "UALBF.QPN.AbundancyBound",
    "UALBF.QPN.Coprime3Omega9Cert",
    "UALBF.QPN.Coprime15Omega16Cert",
    "UALBF.QPN.SmallestPrimeBound",
    "UALBF.QPN.AnalyticalLowerBound",
    "UALBF.QPN.SigmaDiophantine",
    "UALBF.QPN.ABCBridge",
    "UALBF.Engine.Obstruction",
    "Validator.ManifestTheorems",
)
TYPE_CHECK_STMT = (
    "#check (UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10 : "
    "∀ N < 10 ^ 10, ¬ UALBF.IsQuasiperfect N)"
)
TARGET_THEOREMS = (
    "UALBF.Certificate.Soundness.checkCert_sound",
    "UALBF.Certificate.Soundness.checkShardedCert_sound",
    "UALBF.Certificate.StreamChecker.runStream_sound",
    "UALBF.Certificate.Soundness.checkShardedStreamCert_sound",
    "UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10",
    "UALBF.Pure.Arithmetic.chi16_mul_hom",
    "UALBF.Pure.Arithmetic.prod_mod_16_of_mod_8",
    "UALBF.QPN.Obstruction.qpn_mod_16_eq_3",
    "UALBF.QPN.PrasadSunitha.qpn_mod16_conservation",
    "UALBF.Pure.MultiplicativeOrder.prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one",
    "UALBF.Pure.MultiplicativeOrder.prime_dvd_sigma_prime_pow_iff_orderOf_dvd",
    "UALBF.Pure.MultiplicativeOrder.prime_dvd_sigma_prime_pow_of_mod_pow_eq_one",
    "UALBF.QPN.Valuation.qpn_not_orderOf_dvd_val_succ",
    "UALBF.QPN.Valuation.qpn_not_prime_dvd_val_succ_of_dvd_sub_one",
    "UALBF.QPN.Valuation.qpn_not_orderOf_dvd_val_succ_of_dvd_N",
    "UALBF.QPN.Valuation.qpn_not_prime_dvd_val_succ_of_dvd_sub_one_of_dvd_N",
    "UALBF.QPN.Valuation.val_ge_4_of_mod7_2_or_4",
    "UALBF.QPN.Valuation.val_ge_4_of_mod13_3_or_9",
    "UALBF.QPN.Valuation.val_ge_8_of_mod40_11",
    "UALBF.QPN.Valuation.val_ge_8_of_mod56_29",
    "UALBF.QPN.Valuation.val_3_mod_12",
    "UALBF.QPN.Valuation.val_5_mod_120",
    "UALBF.QPN.ValuationOrderCert.checkPrimalityCert_sound",
    "UALBF.QPN.ValuationOrderCert.checkPrimeFloor_sound",
    "UALBF.QPN.ValuationOrderCert.checkFloorTable_sound",
    "UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid",
    "UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_sound",
    "UALBF.QPN.ValuationOrderCert.hasFloor_improvedPrimeFloorTable_sound",
    "UALBF.QPN.ValuationOrderCert.val_11_ge_16",
    "UALBF.QPN.ValuationOrderCert.val_19_ge_16",
    "UALBF.QPN.ValuationOrderCert.val_23_ge_4",
    "UALBF.QPN.ValuationOrderCert.val_29_ge_22",
    "UALBF.QPN.ValuationOrderCert.val_37_ge_30",
    "UALBF.QPN.Div3Omega8.checkDiv3Omega8_sound",
    "UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_19",
    "UALBF.QPN.PrasadSunitha.qpn_omega7_minFac_eq_3",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_5_coprime_3",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_unconditional",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_33_t61",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_33",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_105_t61",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_105",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3_div_19_t61",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3_div_19",
    "UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional",
    "UALBF.Pure.RationalBounds.mod6_pair_inv_cube_le_telescope",
    "UALBF.Pure.RationalBounds.tail_correction_bound_mod6",
    "UALBF.Pure.RationalBounds.tail_correction_bound_generic",
    "UALBF.Pure.RationalBounds.tail_correction_bound",
    "UALBF.QPN.Valuation.val_3_ge_6_of_div_33",
    "UALBF.QPN.Valuation.val_7_ge_4_of_div_19",
    "UALBF.QPN.Valuation.val_11_ge_6_of_div_5",
    "UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9",
    "UALBF.QPN.HagisCohen.qpn_coprime_15_omega_ge_16",
    "UALBF.Pure.QuadraticObstruction.card_quadImage",
    "UALBF.Pure.QuadraticObstruction.card_quadImageNonzero",
    "UALBF.Pure.QuadraticObstruction.card_lifted_prime_pow_survival",
    "UALBF.Pure.QuadraticObstruction.card_crt_disjoint_union_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_prime_qr",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_17_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_43_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_prime_pow_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_15625_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_15625_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_14641_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_14641_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_4826809_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_4826809_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_194481_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_194481_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_2565726409_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_2565726409_survival_card",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_15625",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_194481",
    "UALBF.Pure.DiophantinePower.isUnit_iff_eq_one_or_neg_one",
    "UALBF.Pure.DiophantinePower.two_mul_sq_add_one_eq_cube_iff",
    "UALBF.Pure.DiophantinePower.two_mul_sq_add_one_eq_pow_five_iff",
    "UALBF.Pure.DiophantinePower.two_mul_sq_add_one_eq_pow_prime",
    "UALBF.Pure.DiophantinePower.sigma_prime_sq_not_square",
    "UALBF.Pure.DiophantinePower.sigma_prime_pow_four_isSquare_iff",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_prime",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_square",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_cube",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_fifth_power",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_perfect_power",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_prime_power",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_omega_ge_two",
    "UALBF.QPN.SigmaDiophantine.qpn_two_mul_add_one_omega_ge_two",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_prime_power_mod_48",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_prime_power_exp_dvd",
    "UALBF.Pure.Arithmetic.not_nine_dvd_sq_add_self_add_one",
    "UALBF.Pure.Arithmetic.nat_sqrt_le_of_sq_add_self_add_one_eq",
    "UALBF.Pure.Arithmetic.nat_sqrt_sqrt_le_of_pow_four_sum_eq",
    "UALBF.Pure.RationalBounds.geom_sum_range_le_inv",
    "UALBF.Pure.RationalBounds.sum_pow_le_inv_of_injOn",
    "UALBF.Pure.RationalBounds.sum_pow_mul_pow_le_of_injOn",
    "UALBF.Pure.RationalBounds.sum_prod_pow_le_prod_geom_of_injOn",
    "UALBF.Pure.RationalBounds.sum_prod_pow_le_prod_geom_cap_one_of_injOn",
    "UALBF.Pure.RationalBounds.pred_sq_ge_sixteen_pow_four_mul_succ",
    "UALBF.Pure.RationalBounds.pred_pow_four_ge_sixteen_pow_twelve_mul_succ",
    "UALBF.Pure.RationalBounds.inv_pred_le_rankin_prod",
    "UALBF.QPN.SigmaSmoothness139Verifier.sigma_smoothness_139_small_primes",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_sigma_ge_43",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_sigma_ge_43",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_sigma_ge_139",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_sigma_ge_139",
    "UALBF.QPN.SmoothnessBound.prime_minFac_reduction_139",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_not_42_smooth",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_largest_prime_factor_ge_43",
    "UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_43",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_not_138_smooth",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_largest_prime_factor_ge_139",
    "UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_139",
    "UALBF.QPN.SmoothnessStraddle.verifySmoothnessBound_sound",
    "UALBF.QPN.SmoothnessStraddle.verifySmoothnessBoundSharded_sound",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_53",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_ge_53",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_59",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_ge_59",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_89",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_ge_89",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_97",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_ge_97",
    "UALBF.Pure.ProductMinimization.prod_weight_ge_of_euler_and_card",
    "UALBF.Pure.ProductMinimization.prod_weight_ge_of_euler",
    "UALBF.QPN.AbundancyBound.abundancy_index_le_euler_prod",
    "UALBF.QPN.AbundancyBound.qpn_two_lt_euler_prod",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional_sq",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_15_sq",
    "UALBF.QPN.AnalyticalLowerBound.W_div3_euler_gt_two",
    "UALBF.QPN.AnalyticalLowerBound.W_div5_euler_gt_two",
    "UALBF.QPN.AnalyticalLowerBound.W_cop15_euler_gt_two",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_div_3",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_div_5_coprime_3",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_15",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_3",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional",
    "UALBF.Pure.EulerProduct.odd_euler_prod_sq_lt",
    "UALBF.QPN.SmallestPrimeBound.qpn_minPrime_general_bound",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_7_thirdPrime_le_67",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_8_minPrime_eq_3",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_8_secondPrime_le_13",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_8_bounds",
    "UALBF.QPN.SmallestPrimeBound.qpn_coprime_3_omega_eq_9_dvd_35",
    "UALBF.QPN.SmallestPrimeBound.qpn_coprime_3_omega_eq_9_minPrime_eq_5",
    "UALBF.QPN.SmallestPrimeBound.qpn_coprime_3_omega_eq_9_secondPrime_eq_7",
    "UALBF.QPN.SmallestPrimeBound.qpn_coprime_3_omega_eq_9_thirdPrime_le_13",
    "UALBF.Pure.ABCConjecture.abc_two_mul_sq_succ_powerful_bound",
    "UALBF.Pure.ABCConjecture.natRootFloor_spec",
    "UALBF.Pure.ABCConjecture.le_natRootFloor_of_pow_le",
    "UALBF.Pure.ABCConjecture.natRootFloor_le_of_lt_pow",
    "UALBF.Pure.ABCConjecture.radical_pow_le_of_factorization_ge",
    "UALBF.Pure.ABCConjecture.prime_sub_one_mul_sigma_prime_pow_add_one",
    "UALBF.Pure.ABCConjecture.coprime_prime_sub_one_mul_sigma_prime_pow",
    "UALBF.Pure.ABCConjecture.abc_prime_pow_sigma_radical_lower_bound",
    "UALBF.Pure.ABCConjecture.abc_prime_pow_sigma_squarefull_finiteness",
    "UALBF.Pure.ABCConjecture.radical_le_four_pow_of_primeFactors_le",
    "UALBF.Pure.ABCConjecture.radical_le_four_pow_sup_primeFactors",
    "UALBF.QPN.ABCBridge.qpn_four_full_radical_sq_le_sqrt",
    "UALBF.QPN.ABCBridge.qpn_four_full_squarefull_sigma_is_alpha_beta_powerful",
    "UALBF.QPN.ABCBridge.qpn_abc_radical_sigma_lower_bound",
    "UALBF.QPN.ABCBridge.qpn_abc_powerful_bound",
    "UALBF.QPN.ABCBridge.qpn_abc_powerful_effective_ceiling",
    "UALBF.QPN.ABCBridge.qpn_abc_powerful_effective_ceiling_example",
    "UALBF.QPN.ABCBridge.qpn_abc_powerful_finiteness",
    "UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefull_sigma_finiteness",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound_div_3",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound_div_5",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound_mod8_3",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound_mod8_5",
    "UALBF.QPN.ABCBridge.qpn_abc_local_squarefull_finiteness",
    "UALBF.QPN.ABCBridge.qpn_abc_sigma_largest_prime_factor_log_lower_bound",
    "Validator.valid_theorem_is_proven",
    "Validator.valid_theorem_checksum_matches",
    "Validator.valid_proof_file_nonempty",
    "Validator.valid_proof_file_checksum_matches",
    "Validator.valid_conjectural_theorem_is_conjectural",
    "Validator.valid_conjectural_theorem_has_hypothesis",
    "Validator.valid_conjectural_theorem_checksum_matches",
)


def build_lean_check_input() -> str:
    """Build the Lean stdin script that type-checks the bound theorem and prints axioms."""
    lines = [
        *(f"import {mod}" for mod in AUDIT_MODULES),
        TYPE_CHECK_STMT,
        *(f"#print axioms {thm}" for thm in TARGET_THEOREMS),
    ]
    return "\n".join(lines) + "\n"


def validate_axiom_output(stdout: str) -> list[str]:
    """Validate `#print axioms` output and return a list of error messages (empty on success)."""
    errors: list[str] = []

    for token in FORBIDDEN_TOKENS:
        if token in stdout:
            errors.append(f"Forbidden token '{token}' detected in Lean axiom output.")

    matches = list(
        re.finditer(
            r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            stdout,
            flags=re.MULTILINE,
        )
    )
    if len(matches) != len(TARGET_THEOREMS):
        errors.append(
            f"Expected {len(TARGET_THEOREMS)} axiom reports, got {len(matches)}."
        )
        return errors

    reported_theorems: set[str] = set()
    for thm_match in matches:
        thm_name = thm_match.group(1).strip()
        reported_theorems.add(thm_name)
        axioms_group = thm_match.group(2) or ""
        axioms = {a.strip() for a in axioms_group.split(",") if a.strip()}
        unexpected = axioms - ALLOWED_AXIOMS
        if unexpected:
            errors.append(
                f"Unexpected axioms {sorted(unexpected)} in: '{thm_name}' depends on axioms: [{', '.join(sorted(axioms))}]"
            )

    missing = [thm for thm in TARGET_THEOREMS if thm not in reported_theorems]
    if missing:
        errors.append(f"Missing axiom reports for theorems: {missing}")

    return errors


def main() -> int:
    lean_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4-proofs"
    lean_input = build_lean_check_input()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_input,
        text=True,
        capture_output=True,
        check=False,
        cwd=lean_dir,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        sys.stderr.write(proc.stdout)
        return proc.returncode

    print(proc.stdout.strip())
    errors = validate_axiom_output(proc.stdout)
    if errors:
        for err in errors:
            sys.stderr.write(f"ERROR: {err}\n")
        return 1

    print("Pure-kernel axiom check passed: only standard Lean axioms used.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
