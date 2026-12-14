import Lean.Attributes

/-!
# UALBF Theorem Registry Attributes

Zero-Mathlib Layer 0 module defining compile-time Lean 4 tag attributes for
registering audited core and conjectural theorems directly on their Lean
declarations.
-/

namespace UALBF

/-- Marks an unconditional theorem in the audited UALBF core theorem registry. -/
initialize ualbfCoreTheoremAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `ualbf_core_theorem
    "Marks an unconditional theorem in the audited UALBF core theorem registry."

/-- Marks a conditional or conjectural theorem in the audited UALBF registry. -/
initialize ualbfConjecturalTheoremAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `ualbf_conjectural_theorem
    "Marks a conditional or conjectural theorem in the audited UALBF registry."

end UALBF
