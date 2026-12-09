import os
import subprocess
import sys
import tempfile
from pathlib import Path

from parse_latex_log import (
    parse_blg,
    parse_layout_warnings,
    parse_log,
    unwrap_log_content,
)


def test_unwrap_log_content():
    # Simulated wrapped log content where first line has exactly 79 characters
    content = (
        "This is a line that has exactly 79 characters of content and should be wrapped!\n"
        "onto the next line of output as a single merged line because it was split."
    )
    # The first line has length 79 (without newline)
    first_line = content.splitlines()[0]
    assert len(first_line) == 79

    unwrapped = unwrap_log_content(content)
    # They should be merged without newline
    assert (
        unwrapped
        == "This is a line that has exactly 79 characters of content and should be wrapped!onto the next line of output as a single merged line because it was split."
    )


def test_parse_log_fully_resolved():
    mock_log = """
This is a standard LaTeX log file with no errors or warnings.
Output written on main.pdf (10 pages, 305890 bytes).
Transcript written on main.log.
"""
    refs, cits = parse_log(mock_log)
    assert len(refs) == 0
    assert len(cits) == 0


def test_parse_log_third_party_warnings_ignored():
    mock_log = """
LaTeX Warning: Font shape `OT1/cmss/m/it' in size <10> not available
(Font)              size <10.95> substituted on input line 50.
LaTeX Warning: Underfull \\hbox (badness 10000) in paragraph at lines 12--15
LaTeX Warning: Overfull \\vbox (2.5pt too high) has occurred while \\output is active
Package microtype Warning: Character `a' is not trackable.
"""
    refs, cits = parse_log(mock_log)
    assert len(refs) == 0
    assert len(cits) == 0


def test_parse_log_undefined_references():
    mock_log = """
LaTeX Warning: Reference `sec:intro' on page 3 undefined on input line 45.
LaTeX Warning: Reference 'fig:results' undefined.
"""
    refs, cits = parse_log(mock_log)
    assert refs == ["fig:results", "sec:intro"]
    assert len(cits) == 0


def test_parse_log_undefined_citations():
    mock_log = """
LaTeX Warning: Citation `smith99' on page 10 undefined on input line 120.
Package natbib Warning: Citation 'jones2020' on page 15 undefined.
Package biblatex Warning: Citation 'doe2021' undefined.
"""
    refs, cits = parse_log(mock_log)
    assert len(refs) == 0
    assert cits == ["doe2021", "jones2020", "smith99"]


def test_parse_log_wrapped_keys():
    # Simulating a citation warning where the warning and key wrap at column 79
    # "LaTeX Warning: Citation `very_long_citation_key_that_spans_multiple_lines_to_be" is exactly 79 characters.
    line1 = "LaTeX Warning: Citation `very_long_citation_key_that_spans_multiple_lines_to_be"
    line2 = "test_the_unwrap_feature' on page 5 undefined."
    mock_log = f"{line1}\n{line2}"

    assert len(line1) == 79

    refs, cits = parse_log(mock_log)
    assert len(refs) == 0
    assert cits == [
        "very_long_citation_key_that_spans_multiple_lines_to_betest_the_unwrap_feature"
    ]


def test_parse_log_multiple_keys_in_one_warning():
    mock_log = """
LaTeX Warning: Citation `key1, key2, key3' on page 2 undefined on input line 5.
"""
    refs, cits = parse_log(mock_log)
    assert len(refs) == 0
    assert cits == ["key1", "key2", "key3"]


def test_parse_blg_clean():
    mock_blg = """
This is BibTeX, Version 0.99d (TeX Live 2024)
Capacity: max_strings=200000, hash_size=200000, hash_prime=170003
The top-level auxiliary file: main.aux
The style file: alpha.bst
Database file #1: references.bib
You've used 10 entries,
            2543 wiz_defined-function locations,
            627 strings with 6333 characters,
and the built_in function-call counts, 3541 in all, are:
empty$ -- 281
missing$ -- 6
warning$ -- 0
write$ -- 123
"""
    errors, warnings = parse_blg(mock_blg)
    assert errors == []
    assert warnings == []


def test_parse_blg_warnings():
    mock_blg = """
This is BibTeX, Version 0.99d (TeX Live 2024)
The top-level auxiliary file: main.aux
The style file: alpha.bst
Database file #1: references.bib
Warning--empty journal in gauss1801
--line 125 of file references.bib
Warning--I didn't find a database entry for "nonexistent2026"
(There were 2 warnings)
"""
    errors, warnings = parse_blg(mock_blg)
    assert errors == []
    assert warnings == [
        "Warning--empty journal in gauss1801",
        'Warning--I didn\'t find a database entry for "nonexistent2026"',
    ]


def test_parse_blg_warning_summary_only():
    mock_blg = "(There was 1 warning)\n"
    errors, warnings = parse_blg(mock_blg)
    assert errors == []
    assert warnings == ["(There was 1 warning)"]


def test_parse_blg_errors():
    mock_blg = """
This is BibTeX, Version 0.99d (TeX Live 2024)
The top-level auxiliary file: main.aux
The style file: alpha.bst
Database file #1: references.bib
Repeated entry---line 42 of file references.bib
 : @article{cattaneo1951
 :                      ,
I'm skipping whatever remains of this entry
I couldn't open database file missing.bib
I found no \\bibdata command---while reading file main.aux
(There were 3 error messages)
"""
    errors, warnings = parse_blg(mock_blg)
    assert warnings == []
    assert len(errors) == 4
    assert "Repeated entry---line 42 of file references.bib" in errors
    assert "I'm skipping whatever remains of this entry" in errors
    assert "I couldn't open database file missing.bib" in errors
    assert "I found no \\bibdata command---while reading file main.aux" in errors


def test_parse_blg_error_summary_only():
    mock_blg = "(There was 1 error message)\n"
    errors, warnings = parse_blg(mock_blg)
    assert warnings == []
    assert errors == ["(There was 1 error message)"]


def test_script_execution_success():
    # Test script returning 0 for a clean log and clean .blg
    script_path = str(
        Path(__file__).resolve().parent.parent / "scripts" / "parse_latex_log.py"
    )
    with tempfile.TemporaryDirectory() as tmpdir:
        log_name = os.path.join(tmpdir, "main.log")
        blg_name = os.path.join(tmpdir, "main.blg")
        with open(log_name, "w", encoding="utf-8") as f:
            f.write("A clean LaTeX log file with no warnings.\n")
        with open(blg_name, "w", encoding="utf-8") as f:
            f.write(
                "This is BibTeX, Version 0.99d (TeX Live 2024)\n"
                "The top-level auxiliary file: main.aux\n"
                "warning$ -- 0\n"
            )
        # Explicit .log and .blg arguments
        res = subprocess.run(
            [sys.executable, script_path, log_name, blg_name],
            capture_output=True,
            text=True,
        )
        assert res.returncode == 0
        assert "LaTeX LOG VALIDATION SUCCESS" in res.stdout

        # Implicit sibling .blg resolution
        res_implicit = subprocess.run(
            [sys.executable, script_path, log_name], capture_output=True, text=True
        )
        assert res_implicit.returncode == 0
        assert "LaTeX LOG VALIDATION SUCCESS" in res_implicit.stdout


def test_script_execution_failure():
    # Test script returning 1 for a log with warnings
    script_path = str(
        Path(__file__).resolve().parent.parent / "scripts" / "parse_latex_log.py"
    )
    with tempfile.NamedTemporaryFile(mode="w", suffix=".log", delete=False) as f:
        f.write(
            "LaTeX Warning: Reference `sec:broken' on page 4 undefined on input line 56.\n"
        )
        log_name = f.name
    try:
        res = subprocess.run(
            [sys.executable, script_path, log_name], capture_output=True, text=True
        )
        assert res.returncode == 1
        assert "LaTeX LOG VALIDATION FAILURE" in res.stdout
        assert "sec:broken" in res.stdout
    finally:
        os.remove(log_name)


def test_script_execution_bibtex_warning_failure():
    script_path = str(
        Path(__file__).resolve().parent.parent / "scripts" / "parse_latex_log.py"
    )
    with tempfile.TemporaryDirectory() as tmpdir:
        log_name = os.path.join(tmpdir, "main.log")
        blg_name = os.path.join(tmpdir, "main.blg")
        with open(log_name, "w", encoding="utf-8") as f:
            f.write("A clean LaTeX log file with no warnings.\n")
        with open(blg_name, "w", encoding="utf-8") as f:
            f.write("Warning--empty journal in gauss1801\n(There was 1 warning)\n")

        res = subprocess.run(
            [sys.executable, script_path, log_name, blg_name],
            capture_output=True,
            text=True,
        )
        assert res.returncode == 1
        assert "LaTeX LOG VALIDATION FAILURE" in res.stdout
        assert "BibTeX Warnings" in res.stdout
        assert "Warning--empty journal in gauss1801" in res.stdout


def test_script_execution_bibtex_error_failure():
    script_path = str(
        Path(__file__).resolve().parent.parent / "scripts" / "parse_latex_log.py"
    )
    with tempfile.TemporaryDirectory() as tmpdir:
        log_name = os.path.join(tmpdir, "main.log")
        blg_name = os.path.join(tmpdir, "main.blg")
        with open(log_name, "w", encoding="utf-8") as f:
            f.write("A clean LaTeX log file with no warnings.\n")
        with open(blg_name, "w", encoding="utf-8") as f:
            f.write(
                "You're missing a field name---line 10 of file references.bib\n"
                "(There was 1 error message)\n"
            )

        res = subprocess.run(
            [sys.executable, script_path, log_name, blg_name],
            capture_output=True,
            text=True,
        )
        assert res.returncode == 1
        assert "LaTeX LOG VALIDATION FAILURE" in res.stdout
        assert "BibTeX Errors" in res.stdout
        assert "missing a field name---line 10 of file references.bib" in res.stdout


def test_script_execution_missing_blg_failure():
    script_path = str(
        Path(__file__).resolve().parent.parent / "scripts" / "parse_latex_log.py"
    )
    with tempfile.TemporaryDirectory() as tmpdir:
        log_name = os.path.join(tmpdir, "main.log")
        missing_blg = os.path.join(tmpdir, "main.blg")
        with open(log_name, "w", encoding="utf-8") as f:
            f.write("A clean LaTeX log file with no warnings.\n")

        # Explicit missing .blg path
        res_explicit = subprocess.run(
            [sys.executable, script_path, log_name, missing_blg],
            capture_output=True,
            text=True,
        )
        assert res_explicit.returncode == 1
        assert "LaTeX LOG VALIDATION FAILURE" in res_explicit.stdout
        assert "Missing BibTeX Log File" in res_explicit.stdout

        # Implicit missing sibling .blg path
        res_implicit = subprocess.run(
            [sys.executable, script_path, log_name], capture_output=True, text=True
        )
        assert res_implicit.returncode == 1
        assert "LaTeX LOG VALIDATION FAILURE" in res_implicit.stdout
        assert "Missing BibTeX Log File" in res_implicit.stdout


def test_parse_layout_warnings_detects_float_vbox_and_hbox_over_threshold():
    mock_log = """
LaTeX Warning: Float too large for page by 1420.5pt on input line 703.
Overfull \\vbox (12.34pt too high) has occurred while \\output is active
Overfull \\hbox (14.23456pt too wide) in paragraph at lines 100--105
Overfull \\hbox (1.0pt too wide) in paragraph at lines 110--112
Overfull \\hbox (0.85pt too wide) in paragraph at lines 120--122
Underfull \\hbox (badness 10000) in paragraph at lines 12--15
"""
    warnings = parse_layout_warnings(mock_log)
    assert len(warnings) == 3
    assert any("Float too large for page" in w for w in warnings)
    assert any("Overfull \\vbox (12.34pt too high)" in w for w in warnings)
    assert any("Overfull \\hbox (14.23456pt too wide)" in w for w in warnings)
    assert not any("1.0pt too wide" in w for w in warnings)
    assert not any("0.85pt too wide" in w for w in warnings)


def test_script_execution_fails_on_layout_overflow_warnings():
    script_path = str(
        Path(__file__).resolve().parent.parent / "scripts" / "parse_latex_log.py"
    )
    cases = [
        (
            "float_too_large",
            "LaTeX Warning: Float too large for page by 512.0pt on input line 99.\n",
            1,
        ),
        (
            "overfull_vbox",
            "Overfull \\vbox (3.25pt too high) has occurred while \\output is active\n",
            1,
        ),
        (
            "overfull_hbox_above_1pt",
            "Overfull \\hbox (1.25pt too wide) in paragraph at lines 42--45\n",
            1,
        ),
        (
            "overfull_hbox_at_1pt_allowed",
            "Overfull \\hbox (1.0pt too wide) in paragraph at lines 42--45\n",
            0,
        ),
    ]
    for _name, log_body, expected_rc in cases:
        with tempfile.TemporaryDirectory() as tmpdir:
            log_name = os.path.join(tmpdir, "main.log")
            blg_name = os.path.join(tmpdir, "main.blg")
            with open(log_name, "w", encoding="utf-8") as f:
                f.write(log_body)
            with open(blg_name, "w", encoding="utf-8") as f:
                f.write(
                    "This is BibTeX, Version 0.99d (TeX Live 2024)\nwarning$ -- 0\n"
                )

            res = subprocess.run(
                [sys.executable, script_path, log_name, blg_name],
                capture_output=True,
                text=True,
            )
            assert res.returncode == expected_rc, res.stdout
            if expected_rc == 1:
                assert "LaTeX LOG VALIDATION FAILURE" in res.stdout
                assert "Layout Overflow Warnings" in res.stdout
            else:
                assert "LaTeX LOG VALIDATION SUCCESS" in res.stdout
