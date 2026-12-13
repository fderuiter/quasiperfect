import Lean.Data.Json
import UALBF

open Lean

private def collectTaggedNames (env : Environment) (attr : TagAttribute) : Array String := Id.run do
  let mut names : Array String := #[]
  for modIdx in [:env.header.moduleNames.size] do
    for n in attr.ext.getModuleEntries env modIdx do
      names := names.push n.toString
  return names.qsort (· < ·)

#eval show MetaM Unit from do
  let env ← getEnv
  let core := collectTaggedNames env UALBF.ualbfCoreTheoremAttr
  let conjectural := collectTaggedNames env UALBF.ualbfConjecturalTheoremAttr
  let payload := Json.mkObj [
    ("core_theorems", Json.arr (core.map Json.str)),
    ("conjectural_theorems", Json.arr (conjectural.map Json.str))
  ]
  IO.println payload.compress
