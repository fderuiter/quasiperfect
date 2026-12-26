import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `66` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 2 leaves).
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

def shard66State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 11, 7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 8593585,
    eDen := 4608000,
    uNum := 155190035,
    uDen := 83232000,
    lNum := 6042774842219310556176973944105022022053467662655058709343512375120592702366442469380341536297,
    lDen := 3241114088817067210580001632162244224567986260598791839331617489111882122009698288879802515625,
    mask := 62,
    bit := 128 }

noncomputable def shard66Certs : BTree SubsetStraddleCert :=
  (bn 37847540 ⟨[(2, []), (2, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(pm 29), (pm 37)] st (sp 8 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov))))⟩
  (bn 1901044 ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(pm 29), (pm 37)] st ov)⟩ be be)
  be)

theorem shard66_ok : checkFixedMaxPrimeShard 101 67 13 shard66State shard66Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
