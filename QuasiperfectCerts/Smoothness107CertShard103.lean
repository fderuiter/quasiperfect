import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `103` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness107Cert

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

def shard103State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 68289,
    eDen := 39168,
    uNum := 68289,
    uDen := 39168,
    lNum := 3511353211844161923424178989523,
    lDen := 2013981330381187146155455616649,
    mask := 49,
    bit := 256 }

noncomputable def shard103Certs : BTree SubsetStraddleCert :=
  (bn 355255056 ⟨[(30, []), (2, []), (4, []), (4, []), (12, []), (30, []), (2, []), (30, []), (8, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 116531984 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (6, []), (6, [(pm 5)]), (8, []), (6, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov)⟩
  (bn 77841168 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (8, []), (6, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 9 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov)))⟩
  (bn 40669968 ⟨[(4, []), (2, []), (4, []), (12, []), (30, []), (2, []), (22, []), (8, []), (6, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 346084112 ⟨[(30, []), (2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (30, []), (22, []), (8, []), (6, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 396133136 ⟨[(30, []), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (30, []), (2, []), (8, []), (6, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 368345872 ⟨[(30, []), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (30, []), (2, []), (8, []), (6, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 11 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov)) ov)⟩ be be)
  (bn 482677520 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (4, []), (22, []), (8, []), (6, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov)⟩ be be)))

theorem shard103_ok : checkFixedMaxPrimeShard 103 71 13 shard103State shard103Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
