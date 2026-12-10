# Charm VHS tape for recording UALBF terminal workflow output.
# Run locally or via .github/workflows/readme-maintenance.yml (workflow_dispatch)
# when `vhs` is installed:
#   vhs docs/assets/demo.tape
# Output GIF must stay under 5 MB. When VHS is absent, README.md uses
# docs/assets/terminal-demo.svg as an adaptive CSS-in-SVG fallback.

Output docs/assets/terminal-demo.gif

Set Shell "bash"
Set FontSize 14
Set Width 920
Set Height 420
Set Padding 20
Set Theme "GitHub Dark"

Type "cd ualbf-project"
Enter
Sleep 500ms

Type "python3 reference_search.py --bound 1000 --mode search"
Enter
Sleep 2s

Type "python3 rust-engine/run_gui.py --version"
Enter
Sleep 2s
