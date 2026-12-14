import json
from pathlib import Path

import pytest

import manifest_util


def _sample_bounds(prime_split: int = 61) -> dict:
    return {
        "euler_ceiling": {"num": 19, "den": 10},
        "omega_bounds": {
            "hagis1982": {"proof_bound": 7, "engine_justified_gap": 1},
            "prasad_sunitha": {"proof_bound": 8, "engine_justified_gap": 2},
            "div_5_coprime_3": {"proof_bound": 9, "engine_justified_gap": 1},
        },
        "miller_rabin_20_base_sufficiency": {"is_axiomatic": True},
        "conjectural_bounds": {
            "active": False,
            "conjecture_name": "ABC",
            "target_max_log10_ceiling": 200,
        },
        "crt_obstruction": {"modulus_product": 210, "moduli": [2, 3, 5, 7]},
        "touchard_mod_24": {"modulus": 24, "residues": [1, 13]},
        "search_bounds": {
            "target_min_log10": {"value": 35},
            "target_max_log10": {"value": 100},
            "sieve_limit": {"value": 100000},
            "trial_division_limit": {"value": 5000000},
            "max_exponent": {"value": 64},
            "prefix_stop_threshold": {"value": 12},
            "prime_split_threshold": {"value": prime_split},
            "pollard_rho": {"iteration_limit": 1000, "batch_size": 32},
            "raycast": {"chunk_size": 256},
        },
        "overflow_threshold": {"num": 2, "den": 1},
        "lattice_precision_tolerance": 1e-8,
        "lattice_target_penalty_base": 1e10,
        "prime_factor_list": [3, 5, 7],
        "static_suffix_bounds": [10, 20],
        "static_suffix_bounds_offset": [[10, 20], [10, 15]],
    }


def test_load_lean_toolchain_with_prefix_and_bare(tmp_path: Path):
    tc_file = tmp_path / "ualbf-project" / "lean4-proofs" / "lean-toolchain"
    tc_file.parent.mkdir(parents=True)
    tc_file.write_text("leanprover/lean4:v4.12.0\n", encoding="utf-8")

    assert manifest_util.load_lean_toolchain(tmp_path) == (
        "v4.12.0",
        "leanprover/lean4:v4.12.0",
    )
    assert manifest_util.load_lean_toolchain(tmp_path / "ualbf-project") == (
        "v4.12.0",
        "leanprover/lean4:v4.12.0",
    )

    tc_file.write_text("v4.13.0\n", encoding="utf-8")
    assert manifest_util.load_lean_toolchain(tmp_path) == (
        "v4.13.0",
        "leanprover/lean4:v4.13.0",
    )


def test_load_lean_toolchain_missing(tmp_path: Path):
    assert manifest_util.load_lean_toolchain(tmp_path) is None


def test_load_docs_manifest_paths_from_manifest_and_fallback(tmp_path: Path):
    # Fallback when no docs_manifest.json exists
    fallback = manifest_util.load_docs_manifest_paths(tmp_path)
    assert fallback == [
        str(tmp_path / "README.md"),
        str(tmp_path / "ualbf-project" / "TODO.md"),
        str(tmp_path / "ualbf-project" / "README.md"),
    ]

    custom_fallback = manifest_util.load_docs_manifest_paths(
        tmp_path, fallback_paths=[str(tmp_path / "CUSTOM.md")]
    )
    assert custom_fallback == [str(tmp_path / "CUSTOM.md")]

    # With docs_manifest.json at monorepo root
    manifest_file = tmp_path / "docs_manifest.json"
    manifest_file.write_text(
        json.dumps({"README.md": {"authority": "authoritative"}}), encoding="utf-8"
    )
    assert manifest_util.load_docs_manifest_paths(tmp_path) == [
        str(tmp_path / "README.md")
    ]


def test_toolchain_regex_patterns_match_both_variants():
    text = (
        "<!-- TOOLCHAIN_VERSION_START -->v4.12.0<!-- TOOLCHAIN_VERSION_END -->\n"
        "<!-- LEAN_TOOLCHAIN_ENV_START -->leanprover/lean4:v4.12.0<!-- LEAN_TOOLCHAIN_ENV_END -->"
    )
    v_match = manifest_util.TOOLCHAIN_VERSION_PATTERN.search(text)
    e_match = manifest_util.TOOLCHAIN_ENV_PATTERN.search(text)
    assert v_match is not None and v_match.group(2) == "v4.12.0"
    assert e_match is not None and e_match.group(2) == "leanprover/lean4:v4.12.0"


def test_load_env_manifest_direct_and_fallback(tmp_path: Path, monkeypatch):
    env_file = tmp_path / "env_manifest.json"
    env_file.write_text(json.dumps({"FOO": {"status": "active"}}), encoding="utf-8")

    assert manifest_util.load_env_manifest(tmp_path) == {"FOO": {"status": "active"}}

    empty_dir = tmp_path / "empty"
    empty_dir.mkdir()
    monkeypatch.setattr(manifest_util.env_util, "find_repo_root", lambda: empty_dir)
    assert manifest_util.load_env_manifest(empty_dir) is None


def test_unpack_bounds_manifest_valid_and_invalid_threshold():
    cfg = manifest_util.unpack_bounds_manifest(_sample_bounds(61))
    assert cfg.prime_split_threshold == 61
    assert cfg.baseline_min == 8
    assert cfg.prasad_bound == 10
    assert cfg.div_5_coprime_3_bound == 10
    assert cfg.mr_20_base_axiomatic is True
    assert cfg.crt_moduli == [2, 3, 5, 7]
    assert cfg.touchard_residues == [1, 13]

    with pytest.raises(ValueError, match="Safety Constraint Violation"):
        manifest_util.unpack_bounds_manifest(_sample_bounds(59))


def test_render_rust_manifest_constants():
    cfg = manifest_util.unpack_bounds_manifest(_sample_bounds(61))
    rendered = manifest_util.render_rust_manifest_constants(cfg, "deadbeef")

    assert "// AUTO-GENERATED from bounds_manifest.json. DO NOT EDIT." in rendered
    assert "pub const PRIME_SPLIT_THRESHOLD: u64 = 61;" in rendered
    assert 'pub const CONJECTURE_NAME: &str = "ABC";' in rendered
    assert "pub const TOUCHARD_MOD_24_RESIDUES: [u32; 2] = [1, 13];" in rendered
    assert 'pub const MANIFEST_HASH: &str = "deadbeef";' in rendered
    assert "verus! {" not in rendered


def test_render_env_reference_format_and_ordering():
    manifest = {
        "Z_DEPRECATED": {
            "type": "boolean",
            "default": None,
            "status": "deprecated",
            "description": "Old flag.",
        },
        "A_ACTIVE": {
            "type": "integer",
            "default": 42,
            "status": "active",
            "description": "Primary setting.",
        },
    }
    rendered = manifest_util.render_env_reference(manifest)
    assert "<!-- AUTO-GENERATED from env_manifest.json. DO NOT EDIT. -->" in rendered
    assert "| Variable | Type | Default | Status | Description |" in rendered
    assert "| `A_ACTIVE` | integer | `42` | Active | Primary setting |" in rendered
    assert "| `Z_DEPRECATED` | boolean | `null` | Deprecated | Old flag |" in rendered
    assert rendered.index("A_ACTIVE") < rendered.index("Z_DEPRECATED")


def test_docs_manifest_prefix_rules_and_precedence(tmp_path: Path):
    raw = {
        "README.md": "authoritative",
        ".jules/skills/protected/SKILL.md": "authoritative",
        "prefix_rules": {
            ".jules/skills/": "informal",
        },
    }
    docs_manifest = manifest_util.parse_docs_manifest(raw)
    assert (
        manifest_util.classify_doc_path(".jules/skills/new/SKILL.md", docs_manifest)
        == "informal"
    )
    # Exact path overrides informal prefix rule
    assert (
        manifest_util.classify_doc_path(
            ".jules/skills/protected/SKILL.md", docs_manifest
        )
        == "authoritative"
    )
    # Unmatched and traversal paths fail closed (None)
    assert manifest_util.classify_doc_path("UNREGISTERED.md", docs_manifest) is None
    assert (
        manifest_util.classify_doc_path(".jules/skills/../README.md", docs_manifest)
        is None
    )
    assert manifest_util.classify_doc_path("/.jules/skills/a.md", docs_manifest) is None
    assert (
        manifest_util.classify_doc_path(".jules\\skills\\a.md", docs_manifest) is None
    )
    assert (
        manifest_util.classify_doc_path(".jules/skills/a.md\x00", docs_manifest) is None
    )

    # load_docs_manifest_paths skips prefix_rules key
    manifest_file = tmp_path / "docs_manifest.json"
    manifest_file.write_text(json.dumps(raw), encoding="utf-8")
    paths = manifest_util.load_docs_manifest_paths(tmp_path)
    assert str(tmp_path / "README.md") in paths
    assert str(tmp_path / "prefix_rules") not in paths


@pytest.mark.parametrize(
    "bad_manifest",
    [
        {"prefix_rules": "not-a-dict"},
        {"prefix_rules": {".jules/skills": "informal"}},
        {"prefix_rules": {"../escape/": "informal"}},
        {"prefix_rules": {".jules/skills/": "unknown"}},
        {"../README.md": "authoritative"},
        {"README.md": "bogus"},
    ],
)
def test_parse_docs_manifest_rejects_invalid_schemas(bad_manifest):
    with pytest.raises(ValueError):
        manifest_util.parse_docs_manifest(bad_manifest)


def test_load_proof_manifest_counts_valid_and_live_repo(tmp_path: Path):
    ualbf_dir = tmp_path / "ualbf-project"
    ualbf_dir.mkdir(parents=True)
    manifest_path = ualbf_dir / "proof_manifest.json"
    manifest_path.write_text(
        json.dumps(
            {
                "theorems": [
                    {"name": "T1", "status": "proven"},
                    {"name": "T2", "status": "proven"},
                    {"name": "T3", "status": "conjectural"},
                ],
                "proof_files": [
                    {"file": "A.lean", "checksum": "0" * 64},
                    {"file": "B.lean", "checksum": "1" * 64},
                ],
            }
        ),
        encoding="utf-8",
    )

    expected = manifest_util.ProofManifestCounts(
        proven=2, conjectural=1, total=3, proof_files=2
    )
    assert manifest_util.load_proof_manifest_counts(tmp_path) == expected
    assert manifest_util.load_proof_manifest_counts(ualbf_dir) == expected
    assert manifest_util.load_proof_manifest_counts(manifest_path) == expected

    # Verify against live repository proof_manifest.json when materialized at build time
    live_project = Path(__file__).resolve().parent.parent
    live_manifest = live_project / "proof_manifest.json"
    if live_manifest.exists():
        live_raw = json.loads(live_manifest.read_text(encoding="utf-8"))
        live_counts = manifest_util.load_proof_manifest_counts(live_project)
        assert live_counts.total == len(live_raw["theorems"])
        assert live_counts.proof_files == len(live_raw["proof_files"])
        assert live_counts.proven == sum(
            1 for t in live_raw["theorems"] if t["status"] == "proven"
        )
        assert live_counts.conjectural == sum(
            1 for t in live_raw["theorems"] if t["status"] == "conjectural"
        )


def test_load_proof_manifest_counts_missing_and_malformed(tmp_path: Path):
    with pytest.raises(FileNotFoundError, match="proof_manifest.json not found"):
        manifest_util.load_proof_manifest_counts(tmp_path)

    bad_json = tmp_path / "proof_manifest.json"
    bad_json.write_text("{ invalid json", encoding="utf-8")
    with pytest.raises(ValueError, match="Invalid JSON"):
        manifest_util.load_proof_manifest_counts(bad_json)

    malformed_payloads: tuple[object, ...] = (
        [],
        {"proof_files": []},
        {"theorems": []},
        {"theorems": ["not-a-dict"], "proof_files": []},
        {"theorems": [{"name": "T1", "status": ""}], "proof_files": []},
        {"theorems": [{"name": "T1"}], "proof_files": []},
    )
    for payload in malformed_payloads:
        bad_json.write_text(json.dumps(payload), encoding="utf-8")
        with pytest.raises(ValueError):
            manifest_util.load_proof_manifest_counts(bad_json)
