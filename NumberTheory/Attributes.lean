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

/-- Marks a pure-kernel theorem that must be verified and exported in a structured
    section of `manifest.json` by `Search/ExportManifest/BoundCatalog.lean` and
    `Search/ExportManifest/ManifestJson.lean`. Any `@[ualbf_manifest_bound]`
    declaration not handled by the manifest exporter fails closed. -/
initialize ualbfManifestBoundAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `ualbf_manifest_bound
    "Marks a pure-kernel theorem for structured export in manifest.json."

end NumberTheory.Attributes
