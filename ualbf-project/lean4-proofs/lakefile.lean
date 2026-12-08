import Lake
open System Lake DSL

package ualbf where
  -- Conditionally treat compiler warnings as fatal errors only when requested,
  -- ensuring third-party community dependencies are not broken by warning-as-error.
  moreLeanArgs := if (get_config? warnings_as_errors).isSome then #["-DwarningAsError=true"] else #[]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

lean_lib UALBF

lean_exe validator where
  root := `Validator
