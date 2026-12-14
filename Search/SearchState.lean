import Mathlib.Data.Nat.Basic

namespace UALBF.Engine

structure SearchState where
  n_l : Nat
  s_l : Nat
  last_idx : Nat
  factors : Array UInt64
  sigma_factors : Array Nat
  sigma_factors_u64 : Array UInt64
  active_mask : Array UInt64
  sigma_mod24 : UInt32
  sigma_mod72 : UInt8
  sigma_mod5 : UInt8
  sigma_chi16 : UInt8
deriving Inhabited, Repr

end UALBF.Engine
