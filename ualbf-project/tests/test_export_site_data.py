"""
Unit tests for scripts/export_site_data.py and site_data.schema.json
====================================================================

Covers:
  - Byte-deterministic bundle export across repeated runs
  - Schema validation (valid bundle and negative/malformed cases)
  - Conjectural theorem isolation and exclusion from verified_count
  - Extraction of omega_bounds, dynamic search_bounds, conjectural_bounds,
    arithmetic types (U512/I512), Nix flake checks, env metadata, and SHA-256 provenance
  - --check mode drift detection and diff reporting
  - Makefile and CI workflow integration
"""

from __future__ import annotations

import copy
import json
import shutil
from pathlib import Path

import pytest

import export_site_data
import hash_util

PROJECT_ROOT = Path(__file__).resolve().parent.parent
MONOREPO_ROOT = PROJECT_ROOT.parent
SCRIPTS_DIR = PROJECT_ROOT / "scripts"


def _copy_minimal_repo(tmp_path: Path) -> Path:
    """Copy the 5 authoritative sources and schema into an isolated temp repo."""
    repo = tmp_path / "repo"
    for rel in (
        "ualbf-project/proof_manifest.json",
        "ualbf-project/bounds_manifest.json",
        "ualbf-project/site_data.schema.json",
        "ualbf-project/rust-engine/src/types.rs",
        "env_manifest.json",
        "flake.nix",
    ):
        src = MONOREPO_ROOT / rel
        dst = repo / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
    return repo


def test_deterministic_export_produces_byte_identical_output(tmp_path: Path) -> None:
    """Running the exporter twice in a row produces byte-identical JSON output."""
    out_path = tmp_path / "site-data" / "verified_claims.json"

    rc1 = export_site_data.main(
        ["--repo-root", str(MONOREPO_ROOT), "--output", str(out_path)]
    )
    assert rc1 == 0
    first_bytes = out_path.read_bytes()

    rc2 = export_site_data.main(
        ["--repo-root", str(MONOREPO_ROOT), "--output", str(out_path)]
    )
    assert rc2 == 0
    second_bytes = out_path.read_bytes()

    assert first_bytes == second_bytes
    assert first_bytes.endswith(b"\n")


def test_exported_bundle_matches_authoritative_manifests() -> None:
    """Verify exported bundle fields, theorem counts, bounds, U512, Nix checks, and provenance."""
    bundle = export_site_data.build_site_data_bundle(MONOREPO_ROOT)

    # Theorems: cross-check against authoritative proof_manifest.json so adding proven Lean
    # theorems never causes brittle count drift, while enforcing conjectural exclusion.
    manifest = json.loads(
        (PROJECT_ROOT / "proof_manifest.json").read_text(encoding="utf-8")
    )
    manifest_theorems = manifest["theorems"]
    expected_proven = sum(1 for t in manifest_theorems if t.get("status") == "proven")
    expected_conjectural = sum(
        1 for t in manifest_theorems if t.get("status") == "conjectural"
    )
    expected_total = len(manifest_theorems)
    assert expected_proven >= 99
    assert expected_conjectural == 2
    assert expected_total == expected_proven + expected_conjectural

    summary = bundle["theorems"]["summary"]
    assert summary["total_count"] == expected_total
    assert summary["proven_count"] == expected_proven
    assert summary["verified_count"] == expected_proven
    assert summary["conjectural_count"] == expected_conjectural
    assert len(bundle["theorems"]["proven"]) == expected_proven
    assert len(bundle["theorems"]["conjectural"]) == expected_conjectural

    conjectural_by_name = {t["name"]: t for t in bundle["theorems"]["conjectural"]}
    assert set(conjectural_by_name.keys()) == {
        "UALBF.Pure.ABCConjecture.derive_conjectural_ceiling",
        "UALBF.Pure.ABCConjecture.conjectural_ceiling_size_exclusion",
    }
    for item in conjectural_by_name.values():
        assert item["status"] == "conjectural"
        assert item["hypothesis_dependency"] == "ABCConjectureStatement"

    proven_names = {t["name"] for t in bundle["theorems"]["proven"]}
    assert proven_names.isdisjoint(conjectural_by_name.keys())

    # Omega bounds, dynamic search_bounds, and conjectural_bounds
    assert bundle["omega_bounds"]["prasad_sunitha"]["proof_bound"] == 15
    assert bundle["omega_bounds"]["div_5_coprime_3"]["proof_bound"] == 8
    assert bundle["omega_bounds"]["hagis1982"]["proof_bound"] == 7
    assert bundle["search_bounds"]["sieve_limit"] == 0
    assert bundle["search_bounds"]["max_exponent"] == 0
    assert bundle["conjectural_bounds"]["active"] is False
    assert bundle["conjectural_bounds"]["conjecture_name"] == "ABC Conjecture"

    # Algebraic thresholds, modular obstructions, prime/suffix tables
    assert bundle["euler_ceiling"]["num"] == 20442
    assert bundle["euler_ceiling"]["den"] == 10000
    assert bundle["euler_ceiling"]["div_3"] == {"num": 20522, "den": 10000}
    assert bundle["euler_ceiling"]["div_5_coprime_3"] == {"num": 20442, "den": 10000}
    assert bundle["euler_ceiling"]["is_axiomatic"] is False
    assert bundle["overflow_threshold"] == {
        "num": 2000001,
        "den": 1000000,
        "is_axiomatic": False,
    }
    assert bundle["crt_obstruction"] == {
        "moduli": [3, 5, 7, 11],
        "modulus_product": 1155,
        "is_axiomatic": False,
    }
    assert bundle["touchard_mod_24"]["modulus"] == 24
    assert bundle["touchard_mod_24"]["residues"] == [3, 19]
    assert bundle["touchard_mod_24"]["is_axiomatic"] is False
    assert bundle["miller_rabin_20_base_sufficiency"] == {"is_axiomatic": False}
    assert len(bundle["prime_factor_list"]) > 0
    assert bundle["prime_factor_list"][0] == 3
    assert len(bundle["static_suffix_bounds"]) == len(bundle["prime_factor_list"]) + 1

    # Proof artifacts, cross-language bindings, TCB inventory, and manifest hashes
    assert len(bundle["proof_files"]) == len(manifest["proof_files"])
    assert len(bundle["cross_language_bindings"]) == len(
        manifest["cross_language_bindings"]
    )
    assert len(bundle["tcb_files"]) == len(manifest["tcb_files"])
    assert len(bundle["tcb_files"]) > 0
    assert (
        bundle["manifest_hashes"]["bounds_manifest_hash"]
        == manifest["bounds_manifest_hash"]
    )
    assert (
        bundle["manifest_hashes"]["verified_logic_hash"]
        == manifest["verified_logic_hash"]
    )
    assert (
        bundle["manifest_hashes"]["verified_extension_hash"]
        == manifest["verified_extension_hash"]
    )

    # Verified bounds (staged sharded proof-tree milestones)
    verified_bounds = bundle["verified_bounds"]
    assert verified_bounds["highest_verified_log10"] is None
    milestones_by_id = {m["id"]: m for m in verified_bounds["milestones"]}
    assert milestones_by_id["hagis_cohen_1982_10e35"]["target_log10"] == 35
    assert milestones_by_id["hagis_cohen_1982_10e35"]["status"] == "pending"
    assert milestones_by_id["alekseyev_2026_10e45"]["target_log10"] == 45
    assert milestones_by_id["alekseyev_2026_10e45"]["status"] == "pending"

    # Arithmetic width from types.rs
    assert bundle["arithmetic"]["uint_type"] == "U512"
    assert bundle["arithmetic"]["int_type"] == "I512"
    assert bundle["arithmetic"]["bit_width"] == 512

    # Active Nix flake checks (6 checks including frontend-static and site, no verus-proofs)
    assert bundle["nix_checks"]["count"] == 6
    assert bundle["nix_checks"]["checks"] == [
        "formatting",
        "frontend-static",
        "latex-paper",
        "rust-literals",
        "site",
        "warnings",
    ]
    assert "verus-proofs" not in bundle["nix_checks"]["checks"]

    # Environment variable metadata
    assert bundle["environment"]["total_count"] > 0
    assert "UALBF_SIEVE_LIMIT" in bundle["environment"]["variables"]
    assert bundle["environment"]["variables"]["UALBF_SIEVE_LIMIT"]["default"] == 0

    # SHA-256 provenance hashes match hash_util.hash_file
    assert bundle["provenance"]["hash_algorithm"] == "sha256"
    for rel_path in export_site_data.SOURCE_REL_PATHS:
        expected_hash = hash_util.hash_file(MONOREPO_ROOT / rel_path)
        assert bundle["provenance"]["sources"][rel_path] == expected_hash


def test_committed_site_data_bundle_passes_check_mode() -> None:
    """Running --check against the committed site-data/verified_claims.json succeeds."""
    rc = export_site_data.main(["--check", "--repo-root", str(MONOREPO_ROOT)])
    assert rc == 0


def test_check_mode_fails_with_diff_when_bundle_drifts(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """--check exits non-zero and prints a diff if the on-disk bundle is modified."""
    repo = _copy_minimal_repo(tmp_path)
    out_path = repo / "site-data" / "verified_claims.json"

    assert export_site_data.main(["--repo-root", str(repo)]) == 0
    assert export_site_data.main(["--check", "--repo-root", str(repo)]) == 0

    # Tamper with on-disk bundle
    data = json.loads(out_path.read_text(encoding="utf-8"))
    data["search_bounds"]["sieve_limit"] = 250000
    out_path.write_text(
        json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )

    rc = export_site_data.main(["--check", "--repo-root", str(repo)])
    captured = capsys.readouterr()
    assert rc == 1
    assert "out of sync" in captured.err
    assert "250000" in captured.err


def test_check_mode_fails_when_manifest_changes(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """--check exits non-zero when an underlying manifest changes after export."""
    repo = _copy_minimal_repo(tmp_path)
    assert export_site_data.main(["--repo-root", str(repo)]) == 0

    bounds_path = repo / "ualbf-project" / "bounds_manifest.json"
    bounds = json.loads(bounds_path.read_text(encoding="utf-8"))
    bounds["search_bounds"]["max_exponent"]["value"] = 4
    bounds_path.write_text(json.dumps(bounds, indent=2) + "\n", encoding="utf-8")

    rc = export_site_data.main(["--check", "--repo-root", str(repo)])
    captured = capsys.readouterr()
    assert rc == 1
    assert "out of sync" in captured.err


def test_check_mode_fails_when_bundle_missing(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """--check exits non-zero with remediation when site-data/verified_claims.json is absent."""
    repo = _copy_minimal_repo(tmp_path)
    rc = export_site_data.main(["--check", "--repo-root", str(repo)])
    captured = capsys.readouterr()
    assert rc == 1
    assert "not found" in captured.err


def test_schema_validation_rejects_malformed_bundles() -> None:
    """validate_bundle rejects missing fields, extra keys, bad hashes, and conjectural leakage."""
    schema = json.loads(
        (PROJECT_ROOT / "site_data.schema.json").read_text(encoding="utf-8")
    )
    valid_bundle = export_site_data.build_site_data_bundle(MONOREPO_ROOT)
    export_site_data.validate_bundle(valid_bundle, schema)

    # 1. Extra unexpected property
    bad_extra = copy.deepcopy(valid_bundle)
    bad_extra["generated_at"] = "2026-01-01T00:00:00Z"
    with pytest.raises(
        export_site_data.SchemaValidationError, match="unexpected additional"
    ):
        export_site_data.validate_bundle(bad_extra, schema)

    # 2. Invalid provenance SHA-256 hash
    bad_hash = copy.deepcopy(valid_bundle)
    bad_hash["provenance"]["sources"]["flake.nix"] = "not-a-sha256"
    with pytest.raises(export_site_data.SchemaValidationError, match="pattern"):
        export_site_data.validate_bundle(bad_hash, schema)

    # 3. Conjectural theorem leaked into verified_count
    bad_count = copy.deepcopy(valid_bundle)
    bad_count["theorems"]["summary"]["verified_count"] = 92
    with pytest.raises(export_site_data.SchemaValidationError, match="verified_count"):
        export_site_data.validate_bundle(bad_count, schema)

    # 4. Conjectural theorem placed into proven list
    bad_status = copy.deepcopy(valid_bundle)
    bad_status["theorems"]["proven"].append(bad_status["theorems"]["conjectural"][0])
    with pytest.raises(export_site_data.SchemaValidationError):
        export_site_data.validate_bundle(bad_status, schema)

    # 5. Missing required key
    bad_missing = copy.deepcopy(valid_bundle)
    del bad_missing["nix_checks"]
    with pytest.raises(
        export_site_data.SchemaValidationError, match="missing required"
    ):
        export_site_data.validate_bundle(bad_missing, schema)


def test_extract_theorems_rejects_unknown_status_and_missing_hypothesis() -> None:
    """extract_theorems fails closed on unknown status or missing hypothesis_dependency."""
    with pytest.raises(ValueError, match="Unsupported theorem status"):
        export_site_data.extract_theorems(
            {
                "theorems": [
                    {
                        "name": "UALBF.Fake",
                        "file": "UALBF/Fake.lean",
                        "status": "assumed",
                        "checksum": "a" * 64,
                    }
                ]
            }
        )

    with pytest.raises(ValueError, match="hypothesis_dependency"):
        export_site_data.extract_theorems(
            {
                "theorems": [
                    {
                        "name": "UALBF.Conj",
                        "file": "UALBF/Conj.lean",
                        "status": "conjectural",
                        "checksum": "a" * 64,
                    }
                ]
            }
        )


def test_parsers_reject_invalid_types_rs_and_flake_nix(tmp_path: Path) -> None:
    """Rust types.rs and flake.nix parsers fail clearly on malformed input."""
    bad_types = tmp_path / "types.rs"
    bad_types.write_text("pub type SomethingElse = u64;\n", encoding="utf-8")
    with pytest.raises(ValueError, match="pub type Uint"):
        export_site_data.parse_rust_arithmetic_types(bad_types)

    mismatched_types = tmp_path / "types_mismatch.rs"
    mismatched_types.write_text(
        "pub type Uint = bnum::types::U512;\npub type Int = bnum::types::I256;\n",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="Mismatched arithmetic bit widths"):
        export_site_data.parse_rust_arithmetic_types(mismatched_types)

    bad_flake = tmp_path / "flake.nix"
    bad_flake.write_text("{ outputs = _: {}; }\n", encoding="utf-8")
    with pytest.raises(ValueError, match="checks"):
        export_site_data.parse_flake_checks(bad_flake)


def test_extract_proof_artifacts_and_bounds_details_reject_missing_fields() -> None:
    """extract_proof_artifacts and extract_bounds_details fail clearly on missing fields."""
    with pytest.raises(ValueError, match="proof_files"):
        export_site_data.extract_proof_artifacts({})
    with pytest.raises(ValueError, match="cross_language_bindings"):
        export_site_data.extract_proof_artifacts({"proof_files": []})
    with pytest.raises(ValueError, match="tcb_files"):
        export_site_data.extract_proof_artifacts(
            {"proof_files": [], "cross_language_bindings": []}
        )

    with pytest.raises(ValueError, match="euler_ceiling"):
        export_site_data.extract_bounds_details({})
    with pytest.raises(ValueError, match="div_3"):
        export_site_data.extract_bounds_details(
            {"euler_ceiling": {"num": 1, "den": 1, "is_axiomatic": False}}
        )
    valid_euler = {
        "num": 20442,
        "den": 10000,
        "div_3": {"num": 20522, "den": 10000},
        "div_5_coprime_3": {"num": 20442, "den": 10000},
        "is_axiomatic": False,
    }
    with pytest.raises(ValueError, match="overflow_threshold"):
        export_site_data.extract_bounds_details({"euler_ceiling": valid_euler})
    valid_overflow = {"num": 2000001, "den": 1000000, "is_axiomatic": False}
    with pytest.raises(ValueError, match="crt_obstruction"):
        export_site_data.extract_bounds_details(
            {"euler_ceiling": valid_euler, "overflow_threshold": valid_overflow}
        )
    valid_crt = {"moduli": [3, 5], "modulus_product": 15, "is_axiomatic": False}
    with pytest.raises(ValueError, match="touchard_mod_24"):
        export_site_data.extract_bounds_details(
            {
                "euler_ceiling": valid_euler,
                "overflow_threshold": valid_overflow,
                "crt_obstruction": valid_crt,
            }
        )
    with pytest.raises(ValueError, match="citation"):
        export_site_data.extract_bounds_details(
            {
                "euler_ceiling": valid_euler,
                "overflow_threshold": valid_overflow,
                "crt_obstruction": valid_crt,
                "touchard_mod_24": {
                    "modulus": 24,
                    "residues": [3, 19],
                    "is_axiomatic": False,
                    "justification": "test",
                },
            }
        )
    valid_touchard = {
        "modulus": 24,
        "residues": [3, 19],
        "is_axiomatic": False,
        "justification": "test",
        "citation": {
            "author": "Touchard",
            "year": "1953",
            "title": "Test",
            "identifier": "id",
        },
    }
    with pytest.raises(ValueError, match="miller_rabin_20_base_sufficiency"):
        export_site_data.extract_bounds_details(
            {
                "euler_ceiling": valid_euler,
                "overflow_threshold": valid_overflow,
                "crt_obstruction": valid_crt,
                "touchard_mod_24": valid_touchard,
            }
        )
    with pytest.raises(ValueError, match="prime_factor_list"):
        export_site_data.extract_bounds_details(
            {
                "euler_ceiling": valid_euler,
                "overflow_threshold": valid_overflow,
                "crt_obstruction": valid_crt,
                "touchard_mod_24": valid_touchard,
                "miller_rabin_20_base_sufficiency": {"is_axiomatic": False},
            }
        )
    with pytest.raises(ValueError, match="static_suffix_bounds"):
        export_site_data.extract_bounds_details(
            {
                "euler_ceiling": valid_euler,
                "overflow_threshold": valid_overflow,
                "crt_obstruction": valid_crt,
                "touchard_mod_24": valid_touchard,
                "miller_rabin_20_base_sufficiency": {"is_axiomatic": False},
                "prime_factor_list": [3],
            }
        )


def test_makefile_and_ci_wire_site_data_targets() -> None:
    """Makefile defines export-site-data and verify-site-data, and ci.yml runs verify-site-data."""
    makefile_text = (PROJECT_ROOT / "Makefile").read_text(encoding="utf-8")
    assert "export-site-data" in makefile_text
    assert "verify-site-data" in makefile_text
    assert "python3 scripts/export_site_data.py --check" in makefile_text

    ci_text = (MONOREPO_ROOT / ".github" / "workflows" / "ci.yml").read_text(
        encoding="utf-8"
    )
    assert "verify-python:" in ci_text
    assert "make verify-site-data" in ci_text
