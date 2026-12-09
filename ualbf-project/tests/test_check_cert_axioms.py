"""Unit tests for ualbf-project/scripts/check_cert_axioms.py."""

import subprocess
from unittest import mock

import check_cert_axioms


def _valid_lean_output() -> str:
    return (
        "UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10 : "
        "∀ N < 10 ^ 10, ¬IsQuasiperfect N\n"
        "'UALBF.Certificate.Soundness.checkCert_sound' depends on axioms: "
        "[propext, Classical.choice, Quot.sound]\n"
        "'UALBF.Certificate.Soundness.checkShardedCert_sound' depends on axioms: "
        "[propext, Classical.choice, Quot.sound]\n"
        "'UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10' depends on axioms: "
        "[propext, Classical.choice, Quot.sound]\n"
    )


def test_build_lean_check_input_checks_type_and_all_three_theorems() -> None:
    script = check_cert_axioms.build_lean_check_input()
    assert "import UALBF.Certificate.Bound10Cert" in script
    assert (
        "#check (UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10 : "
        "∀ N < 10 ^ 10, ¬ UALBF.IsQuasiperfect N)"
    ) in script
    for thm in check_cert_axioms.TARGET_THEOREMS:
        assert f"#print axioms {thm}" in script


def test_validate_axiom_output_accepts_standard_axioms() -> None:
    assert check_cert_axioms.validate_axiom_output(_valid_lean_output()) == []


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
    assert any("Expected 3 axiom reports, got 2" in err for err in errors)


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
