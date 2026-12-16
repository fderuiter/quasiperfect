import Search.ZSqrt2Hunter

/-!
# CLI Entrypoint for `lake exe zsqrt2-hunter`

Thin executable wrapper keeping `_root_.main` isolated from the `Search` library
aggregator (`Search.lean`), avoiding duplicate `main` symbol collisions with
other `Search` CLI targets such as `Search.CertEmitterMain`.
-/

def main (args : List String) : IO UInt32 :=
  Search.ZSqrt2Hunter.run args
