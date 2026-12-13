"""Unit tests for documentation link and anchor validation (docs_validation_lib.links)."""

import os
import tempfile
import unittest
from pathlib import Path

import validate_docs

project_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class TestSlugifyAndAnchorExtraction(unittest.TestCase):
    def test_slugify(self):
        self.assertEqual(validate_docs.slugify("Overview"), "overview")
        self.assertEqual(
            validate_docs.slugify("1. Quick Start & Setup!"), "1-quick-start-setup"
        )
        self.assertEqual(validate_docs.slugify("Heading <a name='tag'></a>"), "heading")

    def test_extract_anchors(self):
        content = """# Main Heading

## Sub Heading

```markdown
# Ignored Code Heading
```

<a name="custom-html-anchor"></a>
### Section 2.1 (Details)
"""
        anchors = validate_docs.extract_anchors(content)
        self.assertIn("main-heading", anchors)
        self.assertIn("sub-heading", anchors)
        self.assertIn("custom-html-anchor", anchors)
        self.assertIn("section-21-details", anchors)
        self.assertNotIn("ignored-code-heading", anchors)

    def test_extract_links(self):
        content = """
Here is a [valid link](relative/doc.md#section).
![An image](images/logo.png)

```markdown
[Ignored in code](ignored.md)
```
"""
        links = validate_docs.extract_links(content)
        self.assertEqual(len(links), 2)
        self.assertEqual(links[0][1], "valid link")
        self.assertEqual(links[0][2], "relative/doc.md#section")
        self.assertEqual(links[1][1], "An image")
        self.assertEqual(links[1][2], "images/logo.png")


class TestLinkValidation(unittest.TestCase):
    def test_validate_markdown_links_success(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            doc2 = tmp_path / "doc2.md"

            doc1.write_text(
                "# Doc 1\n\nLink to [Doc 2](doc2.md#section-title).\nLink to [Self](#doc-1).\nLink to [External](https://example.com).\n",
                encoding="utf-8",
            )
            doc2.write_text(
                "# Doc 2\n\n## Section Title\n\nContent.\n", encoding="utf-8"
            )

            registered = ["doc1.md", "doc2.md"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertTrue(valid)

    def test_validate_markdown_links_missing_file(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            doc1.write_text("[Missing File](non_existent.md)\n", encoding="utf-8")

            registered = ["doc1.md"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertFalse(valid)

    def test_validate_markdown_links_missing_anchor(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            doc2 = tmp_path / "doc2.md"

            doc1.write_text(
                "[Bad Anchor](doc2.md#non-existent-anchor)\n", encoding="utf-8"
            )
            doc2.write_text("# Doc 2\n\n## Existing Section\n", encoding="utf-8")

            registered = ["doc1.md", "doc2.md"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertFalse(valid)

    def test_validate_markdown_links_skips_line_anchors_and_code_files(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            code1 = tmp_path / "Main.lean"

            doc1.write_text(
                "[Code line reference](Main.lean#L100-L120)\n", encoding="utf-8"
            )
            code1.write_text(
                'def main : IO Unit := IO.println "hello"\n', encoding="utf-8"
            )

            registered = ["doc1.md"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertTrue(valid)

    def test_validate_markdown_links_c_header_target(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            doc1 = tmp_path / "doc1.md"
            header = tmp_path / "schema.h"

            doc1.write_text(
                "# Doc 1\n\nLink to [Header](schema.h).\nLink with line [Header Line](schema.h#L20).\n",
                encoding="utf-8",
            )
            header.write_text(
                "#include <stddef.h>\n// Heading-like comment: # fake heading\n",
                encoding="utf-8",
            )

            registered = ["doc1.md", "schema.h"]
            valid = validate_docs.validate_markdown_links(tmpdir, registered)
            self.assertTrue(valid)


def test_validate_site_internal_links_detects_broken_and_accepts_valid(
    tmp_path, capsys
):
    """validate_site_internal_links rejects broken withBase/href routes and passes on real repo."""
    pages_dir = tmp_path / "site" / "src" / "pages"
    pages_dir.mkdir(parents=True, exist_ok=True)
    (pages_dir / "index.astro").write_text(
        '<a href={withBase("/bounds/")}>Bounds</a>\n'
        '<a href={withBase("/missing-route/")}>Broken</a>\n',
        encoding="utf-8",
    )
    (pages_dir / "bounds.astro").write_text("<h1>Bounds</h1>\n", encoding="utf-8")

    assert validate_docs.validate_site_internal_links(str(tmp_path)) is False
    captured = capsys.readouterr()
    assert "/missing-route/" in captured.err

    # Fix broken link and verify pass (including Astro static .ts endpoints)
    data_dir = pages_dir / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    (data_dir / "verified-manifests.json.ts").write_text(
        "export function GET() { return new Response('{}'); }\n",
        encoding="utf-8",
    )
    (pages_dir / "index.astro").write_text(
        '<a href={withBase("/bounds/")}>Bounds</a>\n'
        '<a href={withBase("/main.pdf")}>Paper</a>\n'
        '<a href={withBase("/data/verified-manifests.json")}>Manifests</a>\n',
        encoding="utf-8",
    )
    assert validate_docs.validate_site_internal_links(str(tmp_path)) is True

    real_repo_root = os.path.dirname(project_root)
    assert validate_docs.validate_site_internal_links(real_repo_root) is True
