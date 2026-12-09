#!/usr/bin/env python3
import os
import re
import sys


def unwrap_log_content(content: str) -> str:
    """
    Standard LaTeX log wraps lines at 79 or 80 characters.
    Unwraps these wrapped lines to reconstruct long lines and prevent warnings from being broken mid-sentence or mid-key.
    """
    lines = content.splitlines()
    if not lines:
        return ""
    unwrapped = [lines[0]]
    for i in range(1, len(lines)):
        prev_line = lines[i - 1]
        curr_line = lines[i]
        # In pdflatex, the default max_print_line is 79 characters, sometimes 80
        if len(prev_line) in (79, 80):
            unwrapped[-1] += curr_line
        else:
            unwrapped.append(curr_line)
    return "\n".join(unwrapped)


def parse_log(log_content: str):
    """
    Parses LaTeX log content for undefined references and citations.
    Returns a tuple of (missing_references, missing_citations).
    Each is a sorted list of unique missing keys.
    """
    # We will search on both raw and unwrapped content to ensure maximum coverage
    unwrapped_content = unwrap_log_content(log_content)

    # Define regexes for references and citations
    # These match either LaTeX warnings or package-specific warnings, extracting the keys.
    # We support two forms:
    # 1. Quoted keys, which can contain spaces/commas (e.g. `key1, key2') but NOT newlines.
    # 2. Unquoted keys, which are contiguous non-whitespace and non-quote sequences.
    ref_pattern = re.compile(
        r"(?:LaTeX|Package\s+[\w-]+)\s+Warning:\s+Reference\s+(?:[`'‘“\"]+([^`'’”“\"\r\n]+)['’\`”\"]+|([^`'’”“\"'\r\n ]+))\s+(?:on page\s+\d+\s+)?undefined",
        re.IGNORECASE,
    )
    cit_pattern = re.compile(
        r"(?:LaTeX|Package\s+[\w-]+)\s+Warning:\s+Citation\s+(?:[`'‘“\"]+([^`'’”“\"\r\n]+)['’\`”\"]+|([^`'’”“\"'\r\n ]+))\s+(?:on page\s+\d+\s+)?undefined",
        re.IGNORECASE,
    )

    missing_refs = set()
    missing_cits = set()

    for content in (log_content, unwrapped_content):
        # Scan references
        for match in ref_pattern.finditer(content):
            key_str = match.group(1) or match.group(2)
            if key_str:
                # Split by comma in case multiple keys are defined, e.g. \ref{key1, key2}
                for k in key_str.split(","):
                    k_clean = k.strip()
                    if k_clean:
                        missing_refs.add(k_clean)

        # Scan citations
        for match in cit_pattern.finditer(content):
            key_str = match.group(1) or match.group(2)
            if key_str:
                for k in key_str.split(","):
                    k_clean = k.strip()
                    if k_clean:
                        missing_cits.add(k_clean)

    return sorted(list(missing_refs)), sorted(list(missing_cits))


def parse_layout_warnings(
    log_content: str, max_overfull_hbox_pt: float = 1.0
) -> list[str]:
    """
    Parses LaTeX log content for layout overflow warnings:
      - Float too large for page
      - Overfull \\vbox
      - Overfull \\hbox exceeding max_overfull_hbox_pt (default 1.0pt)
    Returns a deduplicated list of matching warning strings in order of appearance.
    """
    unwrapped_content = unwrap_log_content(log_content)

    float_too_large_pattern = re.compile(
        r"(?:LaTeX\s+Warning:\s+)?Float too large for page[^\r\n]*",
        re.IGNORECASE,
    )
    overfull_vbox_pattern = re.compile(
        r"(?:LaTeX\s+Warning:\s+)?Overfull\s+\\vbox\s*\([^)\r\n]*\)[^\r\n]*",
    )
    overfull_hbox_pattern = re.compile(
        r"(?:LaTeX\s+Warning:\s+)?Overfull\s+\\hbox\s*\((\d+(?:\.\d+)?)pt\s+too\s+wide\)[^\r\n]*",
    )

    warnings: list[str] = []
    seen: set[str] = set()

    for line in unwrapped_content.splitlines():
        stripped = line.strip()
        if not stripped:
            continue

        matched_text: str | None = None
        if (m := float_too_large_pattern.search(stripped)) or (
            m := overfull_vbox_pattern.search(stripped)
        ):
            matched_text = m.group(0).strip()
        elif m := overfull_hbox_pattern.search(stripped):
            overflow_pt = float(m.group(1))
            if overflow_pt > max_overfull_hbox_pt:
                matched_text = m.group(0).strip()

        if matched_text and matched_text not in seen:
            seen.add(matched_text)
            warnings.append(matched_text)

    return warnings


def parse_blg(blg_content: str) -> tuple[list[str], list[str]]:
    """
    Parses BibTeX .blg log content for errors and warnings.
    Returns a tuple of (bibtex_errors, bibtex_warnings).
    """
    error_patterns = (
        re.compile(r"(?<!-)---line\s+\d+\s+of\s+file\b", re.IGNORECASE),
        re.compile(r"---while\s+reading\s+file\b", re.IGNORECASE),
        re.compile(r"^\s*I\s+couldn't\s+open\b", re.IGNORECASE),
        re.compile(r"^\s*I\s+found\s+no\b", re.IGNORECASE),
        re.compile(r"^\s*I'm\s+skipping\s+whatever\s+remains\b", re.IGNORECASE),
        re.compile(r"^\s*Repeated\s+entry\b", re.IGNORECASE),
        re.compile(r"^\s*Illegal\s+end\s+of\s+database\s+file\b", re.IGNORECASE),
        re.compile(r"^\s*Illegal,\s+another\b", re.IGNORECASE),
        re.compile(r"^\s*A\s+bad\s+cross\s+reference\b", re.IGNORECASE),
        re.compile(r"^\s*Too\s+many\s+commas\s+in\s+name\b", re.IGNORECASE),
        re.compile(r"^\s*Case\s+mismatch\s+error\b", re.IGNORECASE),
        re.compile(r"^\s*You're\s+missing\s+a\s+field\s+name\b", re.IGNORECASE),
        re.compile(r"^\s*(?:BibTeX\s+)?(?:Fatal\s+)?Error:", re.IGNORECASE),
    )
    error_summary_pattern = re.compile(
        r"^\s*\(There\s+(?:was\s+1\s+error\s+message|were\s+[1-9]\d*\s+error\s+messages)\)\s*$",
        re.IGNORECASE,
    )
    warning_pattern = re.compile(r"^\s*Warning--", re.IGNORECASE)
    warning_summary_pattern = re.compile(
        r"^\s*\(There\s+(?:was\s+1\s+warning|were\s+[1-9]\d*\s+warnings)\)\s*$",
        re.IGNORECASE,
    )

    errors: list[str] = []
    warnings: list[str] = []
    error_summaries: list[str] = []
    warning_summaries: list[str] = []

    for raw_line in blg_content.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if warning_pattern.search(line):
            if line not in warnings:
                warnings.append(line)
        elif warning_summary_pattern.search(line):
            if line not in warning_summaries:
                warning_summaries.append(line)
        elif error_summary_pattern.search(line):
            if line not in error_summaries:
                error_summaries.append(line)
        elif (
            any(pattern.search(line) for pattern in error_patterns)
            and line not in errors
        ):
            errors.append(line)

    if not errors and error_summaries:
        errors.extend(error_summaries)
    if not warnings and warning_summaries:
        warnings.extend(warning_summaries)

    return errors, warnings


def main() -> None:
    if len(sys.argv) < 2:
        # Default to checking paper/main.log or main.log if no file is provided
        possible_defaults = ["paper/main.log", "main.log"]
        log_path = None
        for path in possible_defaults:
            if os.path.exists(path):
                log_path = path
                break
        if not log_path:
            print(
                "Usage: python3 parse_latex_log.py <path_to_log_file> [path_to_blg_file]"
            )
            print(
                "Error: No log file provided, and default log files ('paper/main.log', 'main.log') were not found."
            )
            sys.exit(1)
    else:
        log_path = sys.argv[1]

    if len(sys.argv) >= 3:
        blg_path = sys.argv[2]
    else:
        blg_path = os.path.splitext(log_path)[0] + ".blg"

    if not os.path.exists(log_path):
        print(f"Error: LaTeX log file not found at '{log_path}'.")
        sys.exit(1)

    try:
        with open(log_path, encoding="utf-8", errors="ignore") as f:
            content = f.read()
    except Exception as e:
        print(f"Error: Failed to read log file '{log_path}': {e}")
        sys.exit(1)

    missing_refs, missing_cits = parse_log(content)
    layout_warnings = parse_layout_warnings(content)

    blg_missing = False
    blg_read_error: str | None = None
    bibtex_errors: list[str] = []
    bibtex_warnings: list[str] = []

    if not os.path.exists(blg_path):
        blg_missing = True
    else:
        try:
            with open(blg_path, encoding="utf-8", errors="ignore") as f:
                blg_content = f.read()
            bibtex_errors, bibtex_warnings = parse_blg(blg_content)
        except Exception as e:
            blg_read_error = str(e)

    has_failure = bool(
        missing_refs
        or missing_cits
        or layout_warnings
        or blg_missing
        or blg_read_error
        or bibtex_errors
        or bibtex_warnings
    )

    if has_failure:
        print("=" * 72)
        print("                  LaTeX LOG VALIDATION FAILURE")
        print("=" * 72)
        print(
            "CRITICAL: LaTeX or BibTeX validation errors/warnings were detected in the build!"
        )
        print(f"Source Log File: {log_path}")
        print(f"BibTeX Log File: {blg_path}\n")

        if missing_refs:
            print(f"Missing References ({len(missing_refs)}):")
            for ref in missing_refs:
                print(f"  - {ref}")
            print()

        if missing_cits:
            print(f"Missing Citations ({len(missing_cits)}):")
            for cit in missing_cits:
                print(f"  - {cit}")
            print()

        if layout_warnings:
            print(f"Layout Overflow Warnings ({len(layout_warnings)}):")
            for warn in layout_warnings:
                print(f"  - {warn}")
            print()

        if blg_missing:
            print(f"Missing BibTeX Log File: '{blg_path}' was not found.\n")

        if blg_read_error:
            print(
                f"BibTeX Log Read Error: Failed to read '{blg_path}': {blg_read_error}\n"
            )

        if bibtex_errors:
            print(f"BibTeX Errors ({len(bibtex_errors)}):")
            for err in bibtex_errors:
                print(f"  - {err}")
            print()

        if bibtex_warnings:
            print(f"BibTeX Warnings ({len(bibtex_warnings)}):")
            for warn in bibtex_warnings:
                print(f"  - {warn}")
            print()

        print("Please resolve these LaTeX/BibTeX issues in your paper source files.")
        print("=" * 72)
        sys.exit(1)
    else:
        print("=" * 72)
        print("                  LaTeX LOG VALIDATION SUCCESS")
        print("=" * 72)
        print("All references, citations, and BibTeX logs are clean.")
        print(f"Source Log File: {log_path}")
        print(f"BibTeX Log File: {blg_path}")
        print("=" * 72)
        sys.exit(0)


if __name__ == "__main__":
    main()
