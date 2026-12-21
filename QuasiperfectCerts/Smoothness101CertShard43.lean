import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `43` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 14 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

open UALBF.QPN.SmoothnessStraddle

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private abbrev m8 := ExpWitness.mod8
private abbrev m3 := ExpWitness.mod3
private abbrev cp := ExpWitness.coprime
private abbrev pm := ExpWitness.primeMod8
private abbrev st := StraddleTree.starve
private abbrev ov := StraddleTree.overflow
private abbrev sp := StraddleTree.split
private abbrev bn := @BTree.node SubsetStraddleCert
private abbrev be : BTree SubsetStraddleCert := BTree.empty

def shard43State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 7, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 4,
    eNum := 44135,
    eDen := 27648,
    uNum := 359385,
    uDen := 225792,
    lNum := 55343298875163867,
    lDen := 34771200752640625,
    mask := 22,
    bit := 128 }

noncomputable def shard43Certs : BTree SubsetStraddleCert :=
  (bn 16281178 ⟨[(4, []), (4, []), (2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 7 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 71)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov) ov) ov) ov) ov)⟩
  (bn 6479450 ⟨[(4, []), (2, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩
  (bn 4648538 ⟨[(4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)⟩
  (bn 1764954 ⟨[(2, []), (4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 71)] st ov)))⟩ be be)
  (bn 6142554 ⟨[(4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 71)] st ov)))⟩ be be))
  (bn 10796634 ⟨[(4, []), (2, []), (6, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)))⟩
  (bn 8338522 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (6, []), (2, []), (6, []), (2, [])], (sp 9 6 [(cp 5)] st (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 71)] (sp 2 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov) ov) ov))⟩ be be)
  (bn 13089370 ⟨[(4, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)))⟩ be be)))
  (bn 25280090 ⟨[(2, []), (4, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩
  (bn 17251930 ⟨[(2, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] (sp 0 8 [m8, m8] (sp 12 8 [m8, m8] st (sp 8 10 [(cp 29), (cp 7)] st ov)) ov) ov) ov))⟩
  (bn 16366682 ⟨[(4, []), (4, []), (2, []), (2, []), (4, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (6, []), (2, []), (6, []), (2, [])], (sp 9 6 [(cp 5)] (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] st (sp 3 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 14 8 [m8, m8] st ov) ov)))) ov)⟩ be be)
  (bn 25011802 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(pm 31), m8, m8, (cp 71)] st (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov) ov)))⟩ be be))
  (bn 33501786 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (4, []), (6, []), (2, []), (6, []), (2, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 14 16 [(pm 31), m8, m8, (cp 71)] st ov) ov)⟩
  (bn 32470106 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (6, []), (2, []), (6, []), (2, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 14 16 [(pm 31), m8, m8, (pm 31)] st ov))⟩ be be)
  be)))

theorem shard43_ok : checkFixedMaxPrimeShard 97 67 11 shard43State shard43Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
