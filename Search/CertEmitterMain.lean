import Search.CertEmitter

/-!
# CLI Entrypoint for `lake exe cert-emitter`

Thin executable wrapper keeping `_root_.main` isolated from the `Search` library
aggregator (`Search.lean`), avoiding duplicate `main` symbol collisions with
other `Search` CLI targets such as `Search.ZSqrt2Hunter`.
-/

def main (args : List String) : IO UInt32 :=
  Search.CertEmitter.run args
