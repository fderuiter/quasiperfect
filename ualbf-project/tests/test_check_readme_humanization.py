from pathlib import Path

import pytest

import check_readme_humanization as crh


def test_clean_markdown_passes(tmp_path: Path) -> None:
    md = tmp_path / "README.md"
    md.write_text(
        "# UALBF\n\n"
        "Run `python3 verify_cert.py --proof-tree target/out.json` to verify.\n\n"
        "---\n\n"
        "| Flag | Role |\n"
        "| --- | --- |\n"
        "| --check-specs | Validate generated specs |\n\n"
        "<!-- TOOLCHAIN_VERSION_START -->v4.30.0<!-- TOOLCHAIN_VERSION_END -->\n\n"
        "```bash\n"
        "# Em dash inside code block — allowed in verbatim examples\n"
        "echo --flag\n"
        "```\n",
        encoding="utf-8",
    )
    assert crh.check_file(md) == []


@pytest.mark.parametrize(
    ("text", "expected_rule"),
    [
        ("This uses an em dash \u2014 here.", "em-dash-unicode"),
        ("This uses an entity &mdash; here.", "em-dash-entity"),
        ("This uses an en dash \u2013 here.", "en-dash-unicode"),
        ("This uses an en entity &ndash; here.", "en-dash-entity"),
        ("This uses a prose -- double hyphen.", "prose-double-hyphen"),
        ("We delve into the proofs.", "ai-buzzword-delve"),
        ("A seamless workflow for users.", "ai-buzzword-seamless"),
        ("This leverages Lean 4.", "ai-buzzword-leverage"),
        ("A robust verification pipeline.", "ai-buzzword-robust"),
        ("Not just a tool, it's a framework.", "ai-cliche-not-just"),
        (
            "Whether you're a researcher or auditor, read this.",
            "ai-cliche-whether-youre",
        ),
        (
            "![Logo](docs/assets/logo.svg#gh-dark-mode-only)",
            "deprecated-gh-theme-fragment",
        ),
    ],
)
def test_markdown_violations_detected(
    tmp_path: Path, text: str, expected_rule: str
) -> None:
    md = tmp_path / "README.md"
    md.write_text(text + "\n", encoding="utf-8")
    violations = crh.check_file(md)
    assert any(v.rule_id == expected_rule for v in violations)


def test_svg_clean_and_violations(tmp_path: Path) -> None:
    clean_svg = tmp_path / "clean.svg"
    clean_svg.write_text(
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 40">'
        "<style>:root { --bg: #ffffff; }</style>"
        "<text x='10' y='20'>UALBF Proof Pipeline</text>"
        "</svg>",
        encoding="utf-8",
    )
    assert crh.check_file(clean_svg) == []

    bad_svg = tmp_path / "bad.svg"
    bad_svg.write_text(
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 40">'
        "<text x='10' y='20'>Seamless \u2014 pipeline -- test</text>"
        "</svg>",
        encoding="utf-8",
    )
    rule_ids = {v.rule_id for v in crh.check_file(bad_svg)}
    assert "em-dash-unicode" in rule_ids
    assert "ai-buzzword-seamless" in rule_ids
    assert "prose-double-hyphen" in rule_ids

    malformed_svg = tmp_path / "broken.svg"
    malformed_svg.write_text("<svg><text>unclosed", encoding="utf-8")
    assert any(v.rule_id == "invalid-svg-xml" for v in crh.check_file(malformed_svg))


def test_cli_main_discovery_and_errors(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    (tmp_path / "README.md").write_text("# Clean\n", encoding="utf-8")
    assets = tmp_path / "docs" / "assets"
    assets.mkdir(parents=True)
    (assets / "hero.svg").write_text(
        '<svg xmlns="http://www.w3.org/2000/svg"><text>UALBF</text></svg>',
        encoding="utf-8",
    )

    assert crh.main(["--repo-root", str(tmp_path)]) == 0
    out = capsys.readouterr().out
    assert "passed (2 files checked)" in out

    (tmp_path / "README.md").write_text("Bad \u2014 dash\n", encoding="utf-8")
    assert crh.main(["--repo-root", str(tmp_path)]) == 1
    err = capsys.readouterr().err
    assert "em-dash-unicode" in err

    empty_dir = tmp_path / "empty"
    empty_dir.mkdir()
    assert crh.main(["--repo-root", str(empty_dir)]) == 1

    missing = tmp_path / "missing.md"
    assert crh.main([str(missing)]) == 1
