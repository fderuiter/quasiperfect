"""Markdown anchor/link validation and static site internal route checks."""

import os
import re
import sys

GENERATED_TEX_NAMES: set[str] = {"telemetry.tex", "verification_manifest.tex"}
WEB_CONTENT_EXTENSIONS: tuple[str, ...] = (".astro", ".html", ".mdx")
SITE_INTERNAL_ALLOWED_ASSETS: set[str] = {"/main.pdf"}


def slugify(text: str) -> str:
    """Convert heading text to a markdown anchor slug following GitHub conventions."""
    text = re.sub(r"<[^>]+>", "", text)
    text = text.lower()
    text = re.sub(r"[^\w\s-]", "", text)
    text = re.sub(r"[\s]+", "-", text)
    return text.strip("-")


def extract_anchors(content: str) -> set[str]:
    """Extract all valid section anchor slugs and explicit HTML anchors from markdown content."""
    anchors: set[str] = set()
    in_code_block = False

    for line in content.splitlines():
        line_stripped = line.strip()
        if line_stripped.startswith("```"):
            in_code_block = not in_code_block
            continue
        if in_code_block:
            continue

        m = re.match(r"^(#{1,6})\s+(.+)$", line_stripped)
        if m:
            heading_text = m.group(2).strip()
            heading_text = re.sub(r"\s+#+$", "", heading_text)
            slug = slugify(heading_text)
            if slug:
                anchors.add(slug)
                anchors.add(re.sub(r"-+", "-", slug))

        html_anchors = re.findall(
            r'<(?:a|span|div)[^>]*(?:name|id)=["\']([^"\'\s>]+)["\']',
            line,
            re.IGNORECASE,
        )
        for ha in html_anchors:
            anchors.add(ha)
            anchors.add(slugify(ha))

    return anchors


def extract_links(content: str) -> list[tuple[int, str, str]]:
    """
    Extract markdown links [text](target) and image links ![alt](target) outside fenced code blocks.
    Returns list of tuples: (line_no, link_text, target_url)
    """
    links: list[tuple[int, str, str]] = []
    in_code_block = False

    for idx, line in enumerate(content.splitlines(), start=1):
        line_stripped = line.strip()
        if line_stripped.startswith("```"):
            in_code_block = not in_code_block
            continue
        if in_code_block:
            continue

        matches = re.findall(r"!?\[([^\]]*)\]\(([^)]+)\)", line)
        for text, url in matches:
            links.append((idx, text, url.strip()))

    return links


def validate_markdown_links(repo_root: str, registered_files: list[str]) -> bool:
    """Validate all relative links and section anchor references across registered markdown files."""
    file_anchors: dict[str, set[str]] = {}
    valid = True

    for rel_path in registered_files:
        if not rel_path.endswith(".md"):
            continue
        abs_path = os.path.join(repo_root, rel_path)
        if os.path.exists(abs_path):
            try:
                with open(abs_path, encoding="utf-8") as f:
                    content = f.read()
                file_anchors[rel_path] = extract_anchors(content)
            except Exception as e:
                print(f"Error reading {rel_path}: {e}", file=sys.stderr)

    for rel_path in registered_files:
        if not rel_path.endswith(".md"):
            continue
        abs_path = os.path.join(repo_root, rel_path)
        if not os.path.exists(abs_path):
            continue

        try:
            with open(abs_path, encoding="utf-8") as f:
                content = f.read()
        except Exception:
            continue

        links = extract_links(content)
        dir_path = os.path.dirname(abs_path)

        for line_no, text, url in links:
            if url.startswith(("http://", "https://", "mailto:", "ftp://", "tel:")):
                continue

            if "#" in url:
                target_path, anchor = url.split("#", 1)
            else:
                target_path, anchor = url, None

            if "?" in target_path:
                target_path = target_path.split("?", 1)[0]

            if not target_path:
                target_abs = abs_path
                target_rel = rel_path
            else:
                target_abs = os.path.normpath(os.path.join(dir_path, target_path))
                target_rel = os.path.relpath(target_abs, repo_root)

            if not os.path.exists(target_abs):
                print(
                    f"Error: Broken relative link in '{rel_path}:{line_no}':\n"
                    f"  Link text: '{text}' -> Target path '{target_path}' not found (resolved to '{target_rel}').",
                    file=sys.stderr,
                )
                valid = False
                continue

            if anchor:
                if re.match(
                    r"^L\d+(?:-L\d+)?$", anchor, re.IGNORECASE
                ) or not target_abs.endswith(".md"):
                    continue

                if target_rel in file_anchors:
                    anchors = file_anchors[target_rel]
                elif target_abs.endswith(".md"):
                    try:
                        with open(target_abs, encoding="utf-8") as tf:
                            anchors = extract_anchors(tf.read())
                            file_anchors[target_rel] = anchors
                    except Exception:
                        anchors = set()
                else:
                    anchors = set()

                norm_anchor = slugify(anchor)
                collapsed_anchor = re.sub(r"-+", "-", norm_anchor)

                if (
                    norm_anchor not in anchors
                    and collapsed_anchor not in anchors
                    and anchor not in anchors
                ):
                    print(
                        f"Error: Broken section anchor in '{rel_path}:{line_no}':\n"
                        f"  Link text: '{text}' -> Section anchor '#{anchor}' not found in '{target_rel}'.",
                        file=sys.stderr,
                    )
                    valid = False

    return valid


def discover_web_content_files(repo_root: str) -> list[str]:
    """Return sorted repo-relative paths of authored web content files under site/src/."""
    site_src_dir = os.path.join(repo_root, "site", "src")
    if not os.path.isdir(site_src_dir):
        return []

    exclude_dirs = {"node_modules", "dist", ".astro", "build", "target"}
    discovered: list[str] = []
    for root_dir, dirs, files in os.walk(site_src_dir):
        dirs[:] = [d for d in dirs if d not in exclude_dirs and not d.startswith(".")]
        for filename in files:
            if filename.endswith(WEB_CONTENT_EXTENSIONS):
                rel_path = os.path.relpath(
                    os.path.join(root_dir, filename), repo_root
                ).replace("\\", "/")
                discovered.append(rel_path)

    return sorted(discovered)


def _discover_site_routes(site_src_dir: str) -> set[str]:
    """Build the set of valid internal site routes derived from site/src/pages/."""
    pages_dir = os.path.join(site_src_dir, "pages")
    routes: set[str] = set()
    if not os.path.isdir(pages_dir):
        return routes

    for root_dir, dirs, files in os.walk(pages_dir):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for filename in files:
            if filename.endswith((".ts", ".js")) and not filename.endswith(".d.ts"):
                rel = os.path.relpath(
                    os.path.join(root_dir, filename), pages_dir
                ).replace("\\", "/")
                stem = os.path.splitext(rel)[0]
                if stem:
                    routes.add("/" + stem.strip("/"))
                continue
            if not filename.endswith((".astro", ".md", ".mdx", ".html")):
                continue
            rel = os.path.relpath(os.path.join(root_dir, filename), pages_dir).replace(
                "\\", "/"
            )
            stem = os.path.splitext(rel)[0]
            if stem == "index":
                routes.add("/")
            elif stem.endswith("/index"):
                route_prefix = "/" + stem[: -len("/index")].strip("/")
                routes.add(route_prefix)
                routes.add(route_prefix + "/")
            else:
                route_prefix = "/" + stem.strip("/")
                routes.add(route_prefix)
                routes.add(route_prefix + "/")

    return routes


def validate_site_internal_links(repo_root: str) -> bool:
    """Verify internal route links (withBase('/...') and static href="/...") across site/src/."""
    site_src_dir = os.path.join(repo_root, "site", "src")
    if not os.path.isdir(site_src_dir):
        return True

    valid_routes = _discover_site_routes(site_src_dir)
    if not valid_routes:
        return True

    with_base_re = re.compile(r"""withBase\(\s*['"]([^'"]+)['"]\s*\)""")
    href_re = re.compile(r"""\bhref\s*=\s*['"](/[^'"#?]*)(?:[?#][^'"]*)?['"]""")

    valid = True
    for root_dir, dirs, files in os.walk(site_src_dir):
        dirs[:] = [
            d
            for d in dirs
            if d not in {"node_modules", "dist", ".astro"} and not d.startswith(".")
        ]
        for filename in sorted(files):
            if not filename.endswith((".astro", ".tsx", ".ts", ".html", ".mdx")):
                continue
            abs_path = os.path.join(root_dir, filename)
            rel_path = os.path.relpath(abs_path, repo_root).replace("\\", "/")
            try:
                with open(abs_path, encoding="utf-8") as handle:
                    lines = handle.read().splitlines()
            except OSError as exc:
                print(
                    f"Error reading site source '{rel_path}': {exc}",
                    file=sys.stderr,
                )
                return False

            for line_no, line in enumerate(lines, start=1):
                targets: list[str] = []
                targets.extend(with_base_re.findall(line))
                targets.extend(href_re.findall(line))

                for raw_target in targets:
                    clean_target = raw_target.split("#", 1)[0].split("?", 1)[0]
                    if not clean_target:
                        continue
                    if not clean_target.startswith("/"):
                        clean_target = "/" + clean_target
                    if clean_target in SITE_INTERNAL_ALLOWED_ASSETS:
                        continue
                    if clean_target in valid_routes:
                        continue

                    public_candidate = os.path.join(
                        repo_root, "site", "public", clean_target.lstrip("/")
                    )
                    if os.path.exists(public_candidate):
                        continue

                    print(
                        f"Error: Broken internal site link in '{rel_path}:{line_no}': "
                        f"target '{raw_target}' does not match any page in site/src/pages/.",
                        file=sys.stderr,
                    )
                    valid = False

    return valid
