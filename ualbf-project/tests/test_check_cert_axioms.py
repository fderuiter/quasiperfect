"""Unit tests for ualbf-project/scripts/check_cert_axioms.py."""

import subprocess
from unittest import mock

import check_cert_axioms


def _valid_lean_output() -> str:
    lines = [
        "UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10 : "
        "∀ N < 10 ^ 10, ¬IsQuasiperfect N",
        *(
            f"'{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for thm in check_cert_axioms.TARGET_THEOREMS
        ),
    ]
    return "\n".join(lines) + "\n"


def test_build_lean_check_input_checks_type_and_all_theorems() -> None:
    script = check_cert_axioms.build_lean_check_input()
    for mod in check_cert_axioms.AUDIT_MODULES:
        assert f"import {mod}" in script
    assert (
        "#check (UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10 : "
        "∀ N < 10 ^ 10, ¬ UALBF.IsQuasiperfect N)"
    ) in script
    for thm in check_cert_axioms.TARGET_THEOREMS:
        assert f"#print axioms {thm}" in script
    assert "UALBF.QPN.Div3Omega8.checkDiv3Omega8_sound" in script
    assert "UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_19" in script
    assert "UALBF.QPN.PrasadSunitha.qpn_omega7_minFac_eq_3" in script
    assert "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3" in script
    assert (
        "UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional"
        in script
    )
    assert "UALBF.Pure.DiophantinePower.two_mul_sq_add_one_eq_pow_prime" in script
    assert "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_perfect_power" in script
    assert "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_prime_power" in script
    assert "UALBF.QPN.SigmaDiophantine.qpn_sigma_omega_ge_two" in script


def test_validate_axiom_output_accepts_standard_axioms() -> None:
    assert check_cert_axioms.validate_axiom_output(_valid_lean_output()) == []


def test_validate_axiom_output_accepts_zero_axiom_theorems() -> None:
    zero_ax_output = _valid_lean_output().replace(
        "'Validator.valid_theorem_is_proven' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Validator.valid_theorem_is_proven' does not depend on any axioms",
        1,
    )
    assert check_cert_axioms.validate_axiom_output(zero_ax_output) == []
    assert "Validator.ManifestTheorems" in check_cert_axioms.AUDIT_MODULES
    assert "Validator.valid_theorem_is_proven" in check_cert_axioms.TARGET_THEOREMS
    assert (
        "Validator.valid_theorem_checksum_matches" in check_cert_axioms.TARGET_THEOREMS
    )


def test_validate_axiom_output_accepts_multiline_wrapped_axioms() -> None:
    wrapped = _valid_lean_output().replace(
        "[propext, Classical.choice, Quot.sound]",
        "[propext,\n Classical.choice,\n Quot.sound]",
        2,
    )
    assert check_cert_axioms.validate_axiom_output(wrapped) == []


def test_validate_axiom_output_rejects_forbidden_axioms() -> None:
    bad_output = _valid_lean_output().replace(
        "[propext, Classical.choice, Quot.sound]\n",
        "[propext, Classical.choice, Quot.sound, Lean.ofReduceBool]\n",
        1,
    )
    errors = check_cert_axioms.validate_axiom_output(bad_output)
    assert any("Lean.ofReduceBool" in err for err in errors)


def test_validate_axiom_output_rejects_sorry_and_custom_axioms() -> None:
    bad_output = _valid_lean_output().replace(
        "Quot.sound]",
        "Quot.sound, sorryAx, myCustomAxiom]",
        1,
    )
    errors = check_cert_axioms.validate_axiom_output(bad_output)
    assert any("sorryAx" in err for err in errors)
    assert any("myCustomAxiom" in err for err in errors)


def test_validate_axiom_output_rejects_missing_theorem() -> None:
    incomplete = "\n".join(_valid_lean_output().splitlines()[:-1]) + "\n"
    errors = check_cert_axioms.validate_axiom_output(incomplete)
    expected = len(check_cert_axioms.TARGET_THEOREMS)
    assert any(
        f"Expected {expected} axiom reports, got {expected - 1}" in err
        for err in errors
    )


def test_main_propagates_lean_nonzero_exit() -> None:
    fake_proc = subprocess.CompletedProcess(
        args=["lake", "env", "lean", "--stdin"],
        returncode=2,
        stdout="",
        stderr="unknown constant",
    )
    with mock.patch("check_cert_axioms.subprocess.run", return_value=fake_proc):
        assert check_cert_axioms.main() == 2


def test_main_succeeds_with_valid_output() -> None:
    fake_proc = subprocess.CompletedProcess(
        args=["lake", "env", "lean", "--stdin"],
        returncode=0,
        stdout=_valid_lean_output(),
        stderr="",
    )
    with mock.patch("check_cert_axioms.subprocess.run", return_value=fake_proc):
        assert check_cert_axioms.main() == 0
