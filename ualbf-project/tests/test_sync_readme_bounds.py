from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest

import sync_readme_bounds as mod


def _sample_manifest() -> dict[str, Any]:
    return {
        "schema_version": "2.0",
        "proof_files": [
            {"file": "Quasiperfect/BasicProperties.lean"},
            {"file": "Quasiperfect/Obstruction.lean"},
            {"file": "Quasiperfect/AbundancyBound.lean"},
            {"file": "Quasiperfect/PrasadSunitha.lean"},
            {"file": "QuasiperfectCerts/AnalyticalLowerBoundCert.lean"},
            {"file": "QuasiperfectCerts/LargestPrimeFactorCert.lean"},
            {"file": "QuasiperfectCerts/SigmaSmoothness331Cert.lean"},
            {"file": "QuasiperfectCerts/MultiplicityBoundsCert.lean"},
            {"file": "QuasiperfectCerts/Coprime3Omega10Cert.lean"},
            {"file": "QuasiperfectCerts/Coprime15Omega16Cert.lean"},
            {"file": "QuasiperfectCerts/Coprime105Omega28Cert.lean"},
        ],
        "theorems": [
            {
                "name": "UALBF.QPN.AnalyticalLowerBoundCert.qpn_lower_bound_unconditional",
                "file": "QuasiperfectCerts/AnalyticalLowerBoundCert.lean",
            },
            {
                "name": "UALBF.QPN.LargestPrimeFactorCert.qpn_largest_prime_factor_ge_103",
                "file": "QuasiperfectCerts/LargestPrimeFactorCert.lean",
            },
            {
                "name": "UALBF.QPN.SigmaSmoothness331Cert.qpn_sigma_largest_prime_factor_ge_331",
                "file": "QuasiperfectCerts/SigmaSmoothness331Cert.lean",
            },
            {
                "name": "UALBF.QPN.MultiplicityBoundsCert.qpn_big_omega_ge_24",
                "file": "QuasiperfectCerts/MultiplicityBoundsCert.lean",
            },
            {
                "name": "UALBF.QPN.MultiplicityBoundsCert.qpn_tau_ge_25515",
                "file": "QuasiperfectCerts/MultiplicityBoundsCert.lean",
            },
            {
                "name": "UALBF.QPN.Coprime105Omega28Cert.qpn_coprime_105_omega_ge_28",
                "file": "QuasiperfectCerts/Coprime105Omega28Cert.lean",
            },
        ],
        "bounds": {
            "euler_ceiling": {
                "num": 20067,
                "den": 10000,
                "div_3": {"num": 20092, "den": 10000},
                "div_33": {"num": 200171, "den": 100000},
                "coprime_105": {"num": 200074, "den": 100000},
                "coprime_3_div_19": {"num": 200088, "den": 100000},
            },
            "omega_bounds": {
                "hagis1982": {"proof_bound": 7},
                "div_5_coprime_3": {"proof_bound": 10},
                "prasad_sunitha": {"proof_bound": 16},
            },
            "coprime_partition_omega_bounds": {
                "coprime_21": {
                    "value": 12,
                    "theorem": "UALBF.QPN.Coprime21Omega12Cert.qpn_coprime_21_omega_ge_12",
                },
                "coprime_105": {
                    "value": 28,
                    "theorem": "UALBF.QPN.Coprime105Omega28Cert.qpn_coprime_105_omega_ge_28",
                },
                "coprime_1155": {
                    "value": 42,
                    "theorem": "UALBF.QPN.Coprime1155Omega42Cert.qpn_coprime_1155_omega_ge_42",
                },
                "coprime_15015": {
                    "value": 62,
                    "theorem": "UALBF.QPN.Coprime15015Omega62Cert.qpn_coprime_15015_omega_ge_62",
                },
            },
            "analytical_lower_bounds": {
                "unconditional": {
                    "value_exact": "119713742078038346977614370919309",
                    "log10_floor": 32,
                    "theorem": "UALBF.QPN.AnalyticalLowerBoundCert.qpn_lower_bound_unconditional",
                }
            },
            "prime_factor_bounds": {
                "largest_prime_factor_n": {
                    "value": 103,
                    "theorem": "UALBF.QPN.LargestPrimeFactorCert.qpn_largest_prime_factor_ge_103",
                },
                "second_largest_prime_factor_n": {
                    "value": 71,
                    "theorem": "UALBF.QPN.LargestPrimeFactorCert.qpn_second_largest_prime_factor_ge_71",
                },
                "third_largest_prime_factor_n": {
                    "value": 41,
                    "theorem": "UALBF.QPN.LargestPrimeFactorCert.qpn_third_largest_prime_factor_ge_41",
                },
                "fourth_largest_prime_factor_n": {
                    "value": 29,
                    "theorem": "UALBF.QPN.LargestPrimeFactorCert.qpn_fourth_largest_prime_factor_ge_29",
                },
                "largest_prime_factor_sigma": {
                    "value": 331,
                    "theorem": "UALBF.QPN.SigmaSmoothness331Cert.qpn_sigma_largest_prime_factor_ge_331",
                },
            },
            "multiplicity_bounds": {
                "big_omega_n": {
                    "value": 24,
                    "theorem": "UALBF.QPN.MultiplicityBoundsCert.qpn_big_omega_ge_24",
                }
            },
            "divisor_count_bounds": {
                "tau_n": {
                    "value": 25515,
                    "theorem": "UALBF.QPN.MultiplicityBoundsCert.qpn_tau_ge_25515",
                }
            },
            "overflow_threshold": {"num": 2000001, "den": 1000000},
            "search_bounds": {
                "sieve_limit": {"value": 0},
                "max_exponent": {"value": 0},
            },
        },
    }


def _populate_fixture(
    tmp_path: Path, manifest: dict[str, Any] | None = None
) -> tuple[Path, Path, Path]:
    data = manifest if manifest is not None else _sample_manifest()
    for item in data.get("proof_files", []):
        rel = item["file"] if isinstance(item, dict) else item
        target = tmp_path / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("-- stub\n", encoding="utf-8")

    manifest_path = tmp_path / "manifest.json"
    manifest_path.write_text(json.dumps(data), encoding="utf-8")

    readme_path = tmp_path / "README.md"
    readme_path.write_text(
        "\n".join(
            [
                "# Demo",
                "Toolchain: <!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->",
                "## Verified Bounds and Proofs",
                "",
                mod.START_MARKER,
                "stale content",
                mod.END_MARKER,
                "",
                "<!-- GENERATED_HASH: abcdef -->",
                "",
            ]
        ),
        encoding="utf-8",
    )

    tcb_path = tmp_path / "ualbf-project" / "TCB.md"
    tcb_path.parent.mkdir(parents=True, exist_ok=True)
    tcb_path.write_text(
        "# TCB\nSee `Quasiperfect/PrasadSunitha.lean` and `manifest.json`.\n",
        encoding="utf-8",
    )
    return manifest_path, readme_path, tcb_path


def test_write_and_check_roundtrip(tmp_path: Path) -> None:
    manifest_path, readme_path, tcb_path = _populate_fixture(tmp_path)

    rc_write = mod.main(
        [
            "--write",
            "--manifest",
            str(manifest_path),
            "--readme",
            str(readme_path),
            "--tcb",
            str(tcb_path),
            "--repo-root",
            str(tmp_path),
        ]
    )
    assert rc_write == 0

    rendered_readme = readme_path.read_text(encoding="utf-8")
    assert (
        "<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->"
        in rendered_readme
    )
    assert "<!-- GENERATED_HASH: abcdef -->" in rendered_readme
    assert "1.19714e32" in rendered_readme
    assert "P^+(N) \\ge 103" in rendered_readme
    assert "25,515" in rendered_readme
    assert "200171/100000" in rendered_readme
    assert "200074/100000" in rendered_readme
    assert "200088/100000" in rendered_readme
    assert "Search Target (Non-Proof)" in rendered_readme
    assert "—" not in rendered_readme
    assert "–" not in rendered_readme

    rc_check = mod.main(
        [
            "--check",
            "--manifest",
            str(manifest_path),
            "--readme",
            str(readme_path),
            "--tcb",
            str(tcb_path),
            "--repo-root",
            str(tmp_path),
        ]
    )
    assert rc_check == 0


def test_check_fails_on_drift(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    manifest_path, readme_path, tcb_path = _populate_fixture(tmp_path)
    rc = mod.sync_readme_bounds(
        manifest_path=manifest_path,
        readme_path=readme_path,
        tcb_path=tcb_path,
        repo_root=tmp_path,
        check=True,
    )
    assert rc == 1
    assert "out of sync" in capsys.readouterr().err


def test_check_rejects_retired_manifest_and_broken_lean_paths(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    manifest_path, readme_path, tcb_path = _populate_fixture(tmp_path)
    assert (
        mod.sync_readme_bounds(
            manifest_path=manifest_path,
            readme_path=readme_path,
            tcb_path=tcb_path,
            repo_root=tmp_path,
            check=False,
        )
        == 0
    )

    # Create an unaudited Lean file on disk (not in manifest proof_files)
    unaudited = tmp_path / "Quasiperfect" / "Unaudited.lean"
    unaudited.write_text("-- unaudited\n", encoding="utf-8")

    tcb_path.write_text(
        "\n".join(
            [
                "Retired: bounds_manifest.json and proof_manifest.json.",
                "Missing: Quasiperfect/DoesNotExist.lean.",
                "Unaudited: Quasiperfect/Unaudited.lean.",
            ]
        ),
        encoding="utf-8",
    )

    rc = mod.sync_readme_bounds(
        manifest_path=manifest_path,
        readme_path=readme_path,
        tcb_path=tcb_path,
        repo_root=tmp_path,
        check=True,
    )
    assert rc == 1
    err = capsys.readouterr().err
    assert "bounds_manifest.json" in err
    assert "proof_manifest.json" in err
    assert "Quasiperfect/DoesNotExist.lean" in err
    assert "Quasiperfect/Unaudited.lean" in err


def test_error_paths_and_helpers(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    manifest_path, readme_path, tcb_path = _populate_fixture(tmp_path)

    # Missing markers in README
    readme_path.write_text("# No markers here\n", encoding="utf-8")
    assert (
        mod.sync_readme_bounds(
            manifest_path=manifest_path,
            readme_path=readme_path,
            tcb_path=tcb_path,
            repo_root=tmp_path,
            check=True,
        )
        == 1
    )

    # Missing README file
    readme_path.unlink()
    assert (
        mod.sync_readme_bounds(
            manifest_path=manifest_path,
            readme_path=readme_path,
            tcb_path=tcb_path,
            repo_root=tmp_path,
            check=True,
        )
        == 1
    )

    # Missing manifest file
    assert (
        mod.sync_readme_bounds(
            manifest_path=tmp_path / "missing.json",
            readme_path=readme_path,
            tcb_path=tcb_path,
            repo_root=tmp_path,
            check=True,
        )
        == 1
    )

    # Helper edge cases
    assert mod._format_scientific("12345") == "12,345"
    assert mod._format_exact_int({"value_exact": "25515"}) == "25,515"
    assert mod._extract_proof_file_set(
        {"proof_files": ["Quasiperfect/Basic.lean"]}
    ) == {"Quasiperfect/Basic.lean"}
    assert mod._theorem_file_map({}) == {}
    with pytest.raises(ValueError):
        mod._format_scientific("not-a-number")
    with pytest.raises(ValueError):
        mod._format_ratio({"num": 1, "den": 0}, 4)
    with pytest.raises(ValueError):
        mod._extract_proof_file_set({"proof_files": []})
    with pytest.raises(ValueError):
        mod._extract_proof_file_set({"proof_files": [123]})
    with pytest.raises(ValueError):
        mod.render_verified_bounds_block({})

    # Missing TCB file in validate_docs
    errors = mod.validate_docs(
        docs=[tmp_path / "missing_tcb.md"],
        repo_root=tmp_path,
        proof_files={"Quasiperfect/Basic.lean"},
    )
    assert len(errors) == 1
    assert "does not exist" in errors[0]
    _ = capsys.readouterr()
