import Lean
import Validator.Sha256
import Validator.ManifestTheorems
import Validator.ManifestAudit

namespace Validator

opaque OpaqueCertificate : NonemptyType.{0}
def CertHandle := OpaqueCertificate.type

@[extern "lean_init_cert_class"]
opaque initCertClass : IO Unit

builtin_initialize initCertClass

@[extern "verify_certificate_ffi"]
opaque verifyCertificateFFI (certJson : @& String) (trustedPubKey : @& String) : Except String (String × CertHandle)

def verifyCertificate (certJson : String) (manifest : Manifest) (manifestPath : String) (trustedPubKey : Option String) : IO (Except String String) := do
  match trustedPubKey with
  | none => return Except.error "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set)."
  | some pubKey =>
    match verifyCertificateFFI certJson pubKey with
    | Except.error err => return Except.error s!"ERROR: FFI Validation failed: {err}"
    | Except.ok (manifestHash, _certHandle) =>
      let manifestBytes ← IO.FS.readBinFile manifestPath
      let computedManifestHash := sha256 manifestBytes
      if computedManifestHash != manifestHash then
        return Except.error s!"ERROR: Manifest root hash mismatch! Expected: {manifestHash}, Computed: {computedManifestHash}"
      else
        match ← verifyManifestIntegrityIO manifest manifestPath with
        | Except.error err => return Except.error err
        | Except.ok summary =>
          IO.println summary
          return Except.ok "✓ Certificate successfully verified. Seal of Approval granted."

def runLegacyCertificateVerification (certJson : String) : IO UInt32 := do
  let trustedKey ← IO.getEnv "UALBF_TRUSTED_PUBLIC_KEY"

  IO.println "--- Formally Verified Lean 4 Validator ---"

  let manifestEnvPath ← match ← IO.getEnv "UALBF_PROOF_MANIFEST" with
    | some p => pure p
    | none => pure "proof_manifest.json"

  let pathsToTry := [manifestEnvPath, "proof_manifest.json", "../proof_manifest.json", "../../proof_manifest.json"]

  match ← findAndLoadManifest pathsToTry with
  | Except.error err =>
    IO.eprintln s!"ERROR: {err}"
    return 1
  | Except.ok (manifestPath, manifest) =>
    match ← verifyCertificate certJson manifest manifestPath trustedKey with
    | Except.ok msg =>
      IO.println msg
      return 0
    | Except.error err =>
      IO.eprintln err
      return 1

end Validator
