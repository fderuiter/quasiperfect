"""Documentation synchronization helpers for environment reference, Lean toolchain markers, and proof manifest docs."""

import json
import os
import re
from decimal import Decimal

import manifest_util

_README_SITE_OVERVIEW_ALT_RE = re.compile(
    r"(UALBF interactive research site overview showing )\d+( proven Lean 4 theorems, )\d+( conjectural theorems, )\d+( proof files)"
)
_README_BENTO_PROOFS_ALT_RE = re.compile(
    r"(Lean 4 proof registry showing )\d+( proven and )\d+( conjectural theorems across )\d+( tracked files)"
)
_README_PROOFS_PROSE_RE = re.compile(
    r"(tracks )\d+( proven theorems and )\d+( isolated conjectural theorems across )\d+( Lean files)"
)


def _resolve_docs_dirs(repo_root: str | os.PathLike[str]) -> tuple[str, str]:
    """Resolve `(monorepo_root, ualbf_project_dir)` consistently from either directory."""
    root_str = os.fspath(repo_root)
    monorepo_root, ualbf_project_dir = manifest_util._resolve_repo_layout(root_str)
    if os.path.basename(root_str) == "ualbf-project":
        monorepo_root = os.path.dirname(root_str)
        ualbf_project_dir = root_str
    return monorepo_root, ualbf_project_dir


def _format_decimal_ratio(num: int, den: int) -> str:
    """Format a rational `num / den` as a normalized decimal string without scientific notation."""
    return format((Decimal(num) / Decimal(den)).normalize(), "f")


def _load_euler_ceilings(ualbf_project_dir: str) -> tuple[str, str] | None:
    """Load `(coprime3_ceiling, div3_ceiling)` decimal strings from `bounds_manifest.json` if present."""
    bounds_path = os.path.join(ualbf_project_dir, "bounds_manifest.json")
    if not os.path.isfile(bounds_path):
        return None
    with open(bounds_path, encoding="utf-8") as handle:
        bounds = json.load(handle)
    euler_cfg = bounds.get("euler_ceiling")
    if not isinstance(euler_cfg, dict):
        return None
    num = euler_cfg.get("num")
    den = euler_cfg.get("den")
    div3_cfg = euler_cfg.get("div_3", {})
    div3_num = div3_cfg.get("num", num) if isinstance(div3_cfg, dict) else num
    div3_den = div3_cfg.get("den", den) if isinstance(div3_cfg, dict) else den
    if (
        not isinstance(num, int)
        or isinstance(num, bool)
        or not isinstance(den, int)
        or isinstance(den, bool)
        or not isinstance(div3_num, int)
        or isinstance(div3_num, bool)
        or not isinstance(div3_den, int)
        or isinstance(div3_den, bool)
    ):
        return None
    if den <= 0 or div3_den <= 0:
        return None
    return (
        _format_decimal_ratio(num, den),
        _format_decimal_ratio(div3_num, div3_den),
    )


def _replace_svg_text_by_id(
    content: str, element_id: str, new_text: str, svg_path: str
) -> str:
    """Replace the inner text of a single `<text id="...">...</text>` node without altering SVG markup."""
    pattern = re.compile(
        rf'(<text\b[^>]*\bid="{re.escape(element_id)}"[^>]*>)([^<]*)(</text>)'
    )
    matches = list(pattern.finditer(content))
    if len(matches) != 1:
        raise ValueError(
            f'Expected exactly 1 <text id="{element_id}"> element in {svg_path}, found {len(matches)}.'
        )
    return pattern.sub(
        lambda m: f"{m.group(1)}{new_text}{m.group(3)}", content, count=1
    )


def sync_proof_manifest_docs(repo_root: str | os.PathLike[str]) -> None:
    """Synchronize README.md and metric SVGs with live counts from proof_manifest.json."""
    monorepo_root, ualbf_project_dir = _resolve_docs_dirs(repo_root)
    counts = manifest_util.load_proof_manifest_counts(ualbf_project_dir)
    toolchain = manifest_util.load_lean_toolchain(ualbf_project_dir)
    euler_ceilings = _load_euler_ceilings(ualbf_project_dir)

    readme_path = os.path.join(monorepo_root, "README.md")
    if os.path.isfile(readme_path):
        with open(readme_path, encoding="utf-8") as handle:
            readme_content = handle.read()

        updated_readme = _README_SITE_OVERVIEW_ALT_RE.sub(
            rf"\g<1>{counts.proven}\g<2>{counts.conjectural}\g<3>{counts.proof_files}\g<4>",
            readme_content,
        )
        updated_readme = _README_BENTO_PROOFS_ALT_RE.sub(
            rf"\g<1>{counts.proven}\g<2>{counts.conjectural}\g<3>{counts.proof_files}\g<4>",
            updated_readme,
        )
        updated_readme = _README_PROOFS_PROSE_RE.sub(
            rf"\g<1>{counts.proven}\g<2>{counts.conjectural}\g<3>{counts.proof_files}\g<4>",
            updated_readme,
        )

        if updated_readme != readme_content:
            with open(readme_path, "w", encoding="utf-8") as handle:
                handle.write(updated_readme)
            print(f"Updated proof manifest counts in {readme_path}")

    assets_dir = os.path.join(monorepo_root, "docs", "assets")

    hero_svg = os.path.join(assets_dir, "hero-mark.svg")
    if os.path.isfile(hero_svg):
        with open(hero_svg, encoding="utf-8") as handle:
            svg_content = handle.read()
        updated_svg = _replace_svg_text_by_id(
            svg_content,
            "hero-proven-theorems",
            f"{counts.proven} Proven Theorems",
            hero_svg,
        )
        if updated_svg != svg_content:
            with open(hero_svg, "w", encoding="utf-8") as handle:
                handle.write(updated_svg)
            print(f"Updated proof manifest counts in {hero_svg}")

    tcb_svg = os.path.join(assets_dir, "architecture-tcb.svg")
    if os.path.isfile(tcb_svg):
        with open(tcb_svg, encoding="utf-8") as handle:
            svg_content = handle.read()
        updated_svg = _replace_svg_text_by_id(
            svg_content,
            "tcb-proof-counts",
            f"{counts.proof_files} proof files, {counts.proven} proven, {counts.conjectural} conjectural",
            tcb_svg,
        )
        if euler_ceilings is not None and 'id="tcb-euler-ceilings"' in updated_svg:
            coprime3_str, div3_str = euler_ceilings
            updated_svg = _replace_svg_text_by_id(
                updated_svg,
                "tcb-euler-ceilings",
                f"Euler ceilings: {coprime3_str} (coprime-3), {div3_str}",
                tcb_svg,
            )
        if updated_svg != svg_content:
            with open(tcb_svg, "w", encoding="utf-8") as handle:
                handle.write(updated_svg)
            print(f"Updated proof manifest counts in {tcb_svg}")

    social_svg = os.path.join(assets_dir, "social-preview.svg")
    if os.path.isfile(social_svg):
        with open(social_svg, encoding="utf-8") as handle:
            svg_content = handle.read()
        updated_svg = _replace_svg_text_by_id(
            svg_content,
            "social-theorems-ratio",
            f"{counts.proven} / {counts.total}",
            social_svg,
        )
        updated_svg = _replace_svg_text_by_id(
            updated_svg,
            "social-proof-files",
            f"across {counts.proof_files} proof files",
            social_svg,
        )
        if euler_ceilings is not None:
            coprime3_str, div3_str = euler_ceilings
            if 'id="social-euler-coprime3"' in updated_svg:
                updated_svg = _replace_svg_text_by_id(
                    updated_svg,
                    "social-euler-coprime3",
                    coprime3_str,
                    social_svg,
                )
            if 'id="social-euler-div3"' in updated_svg:
                updated_svg = _replace_svg_text_by_id(
                    updated_svg,
                    "social-euler-div3",
                    f"{div3_str} for 3-divisible N",
                    social_svg,
                )
        if toolchain is not None and 'id="social-toolchain-footer"' in updated_svg:
            version_str, _ = toolchain
            updated_svg = _replace_svg_text_by_id(
                updated_svg,
                "social-toolchain-footer",
                f"Lean 4 {version_str}  |  Rust 512-bit Engine  |  Python Reference Search  |  Astro Site &amp; LaTeX Paper",
                social_svg,
            )
        if updated_svg != svg_content:
            with open(social_svg, "w", encoding="utf-8") as handle:
                handle.write(updated_svg)
            print(f"Updated proof manifest counts in {social_svg}")


def sync_env_docs(repo_root: str | os.PathLike[str]) -> None:
    """Regenerate ualbf-project/ENV_REFERENCE.md from env_manifest.json when out of sync."""
    monorepo_root, ualbf_project_dir = _resolve_docs_dirs(repo_root)

    manifest = None
    for cand in (monorepo_root, ualbf_project_dir):
        if os.path.exists(os.path.join(cand, "env_manifest.json")):
            manifest = manifest_util.load_env_manifest(cand)
            break
    if manifest is None:
        return

    rendered = manifest_util.render_env_reference(manifest)
    target_path = os.path.join(ualbf_project_dir, "ENV_REFERENCE.md")
    os.makedirs(os.path.dirname(target_path), exist_ok=True)

    existing_content: str | None = None
    if os.path.exists(target_path):
        with open(target_path, encoding="utf-8") as f:
            existing_content = f.read()

    if existing_content != rendered:
        with open(target_path, "w", encoding="utf-8") as f:
            f.write(rendered)
        print(f"Updated environment variable reference in {target_path}")


def sync_toolchain_docs(repo_root: str | os.PathLike[str]) -> None:
    """Update Lean toolchain version and environment markers in registered docs."""
    root_str = os.fspath(repo_root)
    toolchain = manifest_util.load_lean_toolchain(root_str)
    if toolchain is None:
        toolchain_path = os.path.join(
            root_str, "ualbf-project", "lean4-proofs", "lean-toolchain"
        )
        print(f"Warning: {toolchain_path} not found.")
        return

    version_str, env_str = toolchain
    target_files = manifest_util.load_docs_manifest_paths(root_str)

    for target_path in target_files:
        if not os.path.exists(target_path):
            continue

        with open(target_path, encoding="utf-8") as f:
            content = f.read()

        new_content = manifest_util.TOOLCHAIN_VERSION_PATTERN.sub(
            r"\g<1>" + version_str + r"\g<3>", content
        )
        new_content = manifest_util.TOOLCHAIN_ENV_PATTERN.sub(
            r"\g<1>" + env_str + r"\g<3>", new_content
        )

        if new_content != content:
            with open(target_path, "w", encoding="utf-8") as f:
                f.write(new_content)
            print(f"Updated toolchain markers in {target_path}")
