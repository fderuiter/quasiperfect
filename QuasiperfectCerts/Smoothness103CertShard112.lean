import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `112` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 4 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness103Cert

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

def shard112State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 11, 7, 101],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1718717,
    eDen := 1152000,
    uNum := 1718717,
    uDen := 1152000,
    lNum := 7469540161850769923415244403102680066665888491971711113323828205244919987036295995468379298256321,
    lDen := 5006887357164421643072788442651442506583120867600340437664245185602867420152032711489162619345409,
    mask := 60,
    bit := 128 }

noncomputable def shard112Certs : BTree SubsetStraddleCert :=
  (bn 117300704 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (4, []), (30, [])], (sp 17 10 [(cp 29), (pm 37)] st (sp 11 6 [(cp 11)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 4 12 [(cp 11), (cp 7), (pm 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st ov))))) ov))⟩
  (bn 83883488 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (8, []), (6, []), (16, []), (4, []), (30, [])], (sp 17 10 [(pm 29), (cp 37)] (sp 12 6 [(cp 11)] st ov) ov)⟩
  (bn 67059168 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (4, []), (30, [])], (sp 17 10 [(cp 29), (cp 37)] st (sp 11 6 [(cp 11)] st ov))⟩ be be)
  be)
  (bn 122158560 ⟨[(2, []), (2, []), (4, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (4, []), (30, [])], (sp 16 10 [(cp 29), (cp 37)] (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 0 8 [m8, m8] st ov) ov) ov) ov) ov) ov)⟩ be be))

theorem shard112_ok : checkFixedMaxPrimeShard 101 67 13 shard112State shard112Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
