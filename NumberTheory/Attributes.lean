import Lean.Attributes

/-!
# UALBF Theorem Registry Attributes

Zero-Mathlib Layer 0 module defining compile-time Lean 4 tag attributes for
registering audited core and conjectural theorems directly on their Lean
declarations.
-/

namespace NumberTheory.Attributes

/-- Marks an unconditional theorem in the audited UALBF core theorem registry. -/
initialize ualbfCoreTheoremAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `ualbf_core_theorem
    "Marks an unconditional theorem in the audited UALBF core theorem registry."

/-- Marks a conditional or conjectural theorem in the audited UALBF registry. -/
initialize ualbfConjecturalTheoremAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `ualbf_conjectural_theorem
    "Marks a conditional or conjectural theorem in the audited UALBF registry."

/-- Marks a `Prop` definition representing an unproven conditional hypothesis (e.g. ABC conjecture,
    complex BHV cyclotomic bound, or isolated high-exponent stem predicate). Any theorem whose
    type references a `@[conditional_hypothesis]` constant is automatically classified as
    `conjectural` by `Search/ExportManifest.lean` and rejected if tagged `@[ualbf_core_theorem]`. -/
initialize conditionalHypothesisAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `conditional_hypothesis
    "Marks a Prop hypothesis that renders any theorem referencing it in its type conditional."

end NumberTheory.Attributes
