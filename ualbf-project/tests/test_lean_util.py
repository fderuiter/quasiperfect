import os
from pathlib import Path

import pytest

import lean_util


def test_iter_lean_proof_files_filters_excluded_and_lake(tmp_path: Path):
    (tmp_path / "UALBF").mkdir()
    (tmp_path / "UALBF" / "Core.lean").write_text("theorem t : True := trivial\n")
    (tmp_path / "UALBF" / "Notes.txt").write_text("not lean\n")
    (tmp_path / "lakefile.lean").write_text("-- excluded\n")
    (tmp_path / "find_axioms.lean").write_text("-- excluded\n")
    (tmp_path / "Validator.lean").write_text("-- excluded\n")
    validator_dir = tmp_path / "Validator"
    validator_dir.mkdir()
    (validator_dir / "Sha256.lean").write_text("-- excluded validator lib\n")
    (validator_dir / "ManifestTheorems.lean").write_text("-- excluded validator lib\n")

    lake_dir = tmp_path / ".lake" / "packages" / "mathlib"
    lake_dir.mkdir(parents=True)
    (lake_dir / "Mathlib.lean").write_text("-- inside .lake\n")

    found = list(lean_util.iter_lean_proof_files(tmp_path))
    rel_paths = [rel for _, rel in found]
    assert rel_paths == [os.path.join("UALBF", "Core.lean")]
    assert found[0][0] == str(tmp_path / "UALBF" / "Core.lean")


def test_iter_lean_proof_files_missing_dir(tmp_path: Path):
    missing = tmp_path / "does-not-exist"
    assert list(lean_util.iter_lean_proof_files(missing)) == []


def test_scan_lean_scopes_nested_namespaces_sections_and_mutual():
    content = """
    namespace UALBF
    section Helper
    def helper_fn := 1
    end Helper
    namespace Engine
    mutual
    def even_fn := 0
    def odd_fn := 1
    end
    theorem main_thm : True := trivial
    end Engine
    def string_guard := "namespace Fake theorem fake_thm"
    end UALBF
    lemma top_level : True := trivial
    """
    keywords = (
        "namespace|section|end|def|theorem|lemma|structure|inductive|class|"
        "instance|abbrev|axiom|opaque|macro|syntax|elab|notation|mutual"
    )
    results = lean_util.scan_lean_scopes(content, keywords, track_mutual=True)
    fqns = [fqn for _, _, fqn in results]
    assert fqns == [
        "UALBF.helper_fn",
        "UALBF.Engine.even_fn",
        "UALBF.Engine.odd_fn",
        "UALBF.Engine.main_thm",
        "UALBF.string_guard",
        "top_level",
    ]


def test_scan_lean_scopes_named_end_unwinds_stack_and_unknown_end_pops():
    content = """
    namespace Outer
    section Inner
    namespace Deep
    theorem inside_deep : True := trivial
    end Outer
    theorem after_unwind : True := trivial
    namespace Temp
    end UnknownName
    theorem after_fallback_pop : True := trivial
    """
    results = lean_util.scan_lean_scopes(
        content, "namespace|section|end|theorem", track_mutual=False
    )
    assert [fqn for _, _, fqn in results] == [
        "Outer.Deep.inside_deep",
        "after_unwind",
        "after_fallback_pop",
    ]


def test_scan_lean_scopes_axiom_mode():
    content = """
    namespace UALBF.QPN
    axiom custom_axiom : Prop
    axiom propext : Prop
    end UALBF.QPN
    """
    results = lean_util.scan_lean_scopes(
        content, "namespace|section|end|axiom", track_mutual=False
    )
    assert results == [
        ("axiom", "custom_axiom", "UALBF.QPN.custom_axiom"),
        ("axiom", "propext", "UALBF.QPN.propext"),
    ]


def test_get_lake_artifact_past_mtime_scans_all_extensions(tmp_path: Path):
    lake_build = tmp_path / ".lake" / "build"
    lake_build.mkdir(parents=True)

    f_olean = lake_build / "Mod.olean"
    f_trace = lake_build / "Mod.trace"
    f_ignored = lake_build / "README.md"
    f_olean.write_bytes(b"")
    f_trace.write_bytes(b"")
    f_ignored.write_bytes(b"")

    os.utime(f_olean, (10000.0, 10000.0))
    os.utime(f_trace, (8000.0, 8000.0))
    os.utime(f_ignored, (1000.0, 1000.0))

    past = lean_util.get_lake_artifact_past_mtime(tmp_path)
    assert past == pytest.approx(8000.0 - 3600.0)


def test_get_lake_artifact_past_mtime_clamps_to_zero_and_handles_missing(
    tmp_path: Path,
):
    assert lean_util.get_lake_artifact_past_mtime(tmp_path) == 0.0

    lake_dir = tmp_path / ".lake"
    lake_dir.mkdir()
    artifact = lake_dir / "lib.a"
    artifact.write_bytes(b"")
    os.utime(artifact, (100.0, 100.0))

    assert lean_util.get_lake_artifact_past_mtime(tmp_path) == 0.0


def test_get_lake_artifact_past_mtime_uses_custom_walk_fn(tmp_path: Path):
    lake_dir = tmp_path / ".lake"
    lake_dir.mkdir()
    artifact = lake_dir / "obj.o"
    artifact.write_bytes(b"")
    os.utime(artifact, (5000.0, 5000.0))

    called = []

    def custom_walk(top: str):
        called.append(top)
        return os.walk(top)

    past = lean_util.get_lake_artifact_past_mtime(tmp_path, walk_fn=custom_walk)
    assert called == [str(lake_dir)]
    assert past == pytest.approx(5000.0 - 3600.0)


def test_resolve_theorem_file_direct_fallback_and_default(tmp_path: Path):
    cwd = tmp_path / "lean4-proofs"
    (cwd / "UALBF" / "Engine").mkdir(parents=True)
    (cwd / "UALBF" / "Engine" / "Alpha.lean").write_text(
        "theorem ruleA_safe : True := trivial\n"
    )
    (cwd / "UALBF" / "Other.lean").write_text("lemma hidden_lemma : True := trivial\n")
    (cwd / "UALBF.lean").write_text("-- aggregator\n")

    disk_files = [
        os.path.join("UALBF", "Engine", "Alpha.lean"),
        os.path.join("UALBF", "Other.lean"),
        "UALBF.lean",
    ]

    # Direct module-prefix resolution
    assert (
        lean_util.resolve_theorem_file(
            "UALBF.Engine.Alpha.ruleA_safe", cwd, cwd, disk_files, "UALBF.lean"
        )
        == "UALBF/Engine/Alpha.lean"
    )

    # Fallback scan through disk_proof_files
    assert lean_util.resolve_theorem_file(
        "UALBF.Missing.hidden_lemma", cwd, cwd, disk_files, "UALBF.lean"
    ) == os.path.join("UALBF", "Other.lean")

    # Default when not found anywhere
    assert (
        lean_util.resolve_theorem_file(
            "UALBF.Pure.nonexistent_thm",
            cwd,
            cwd,
            disk_files,
            "UALBF/Pure/ABCConjecture.lean",
        )
        == "UALBF/Pure/ABCConjecture.lean"
    )


def test_iter_lean_proof_files_is_sorted(tmp_path: Path):
    (tmp_path / "UALBF" / "Z").mkdir(parents=True)
    (tmp_path / "UALBF" / "A").mkdir(parents=True)
    (tmp_path / "UALBF" / "Z" / "Beta.lean").write_text("")
    (tmp_path / "UALBF" / "A" / "Alpha.lean").write_text("")
    (tmp_path / "UALBF" / "A" / "Gamma.lean").write_text("")

    rel_paths = [rel for _, rel in lean_util.iter_lean_proof_files(tmp_path)]
    assert rel_paths == sorted(rel_paths)


def test_resolve_theorem_file_disambiguates_duplicate_short_names_by_namespace(
    tmp_path: Path,
):
    cwd = tmp_path / "lean4-proofs"
    (cwd / "UALBF" / "Certificate").mkdir(parents=True)
    (cwd / "UALBF" / "QPN").mkdir(parents=True)
    (cwd / "UALBF" / "Certificate" / "Soundness.lean").write_text(
        "namespace UALBF.Certificate.Soundness\n"
        "theorem checkSkeletonNode_sound : True := trivial\n"
        "end UALBF.Certificate.Soundness\n"
    )
    (cwd / "UALBF" / "QPN" / "Div3Omega8Verifier.lean").write_text(
        "namespace UALBF.QPN.Div3Omega8\n"
        "theorem checkSkeletonNode_sound : True := trivial\n"
        "end UALBF.QPN.Div3Omega8\n"
    )

    forward_files = [
        "UALBF/Certificate/Soundness.lean",
        "UALBF/QPN/Div3Omega8Verifier.lean",
    ]
    reversed_files = list(reversed(forward_files))

    for disk_files in (forward_files, reversed_files):
        assert (
            lean_util.resolve_theorem_file(
                "UALBF.QPN.Div3Omega8.checkSkeletonNode_sound",
                cwd,
                cwd,
                disk_files,
                "UALBF.lean",
            )
            == "UALBF/QPN/Div3Omega8Verifier.lean"
        )
        assert (
            lean_util.resolve_theorem_file(
                "UALBF.Certificate.Soundness.checkSkeletonNode_sound",
                cwd,
                cwd,
                disk_files,
                "UALBF.lean",
            )
            == "UALBF/Certificate/Soundness.lean"
        )
