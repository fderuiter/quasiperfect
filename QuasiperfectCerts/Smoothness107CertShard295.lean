import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `295` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard295State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 45056011,
    eDen := 29082240,
    uNum := 45056011,
    uDen := 29082240,
    lNum := 1696270884153484703691302966384131558512095349377499546946443,
    lDen := 1094890796620878163432053583720159794279645010204313283789961,
    mask := 220,
    bit := 256 }

noncomputable def shard295Certs : BTree SubsetStraddleCert :=
  (bn 289406400 ⟨[(30, []), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)⟩
  (bn 268164544 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 258866624 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be)
  be)
  (bn 448724416 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 11 6 [(cp 11)] (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 18 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 13 12 [(cp 29), (cp 7), (cp 11)] st (sp 15 40 [(cp 61), m8, m8, (cp 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 53)] st ov))))) ov) ov)⟩
  (bn 318750144 ⟨[(30, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 11 6 [(cp 11)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(cp 11), (cp 7), (pm 37), (cp 23)] st (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st ov))))⟩ be be)
  be))

theorem shard295_ok : checkFixedMaxPrimeShard 103 71 13 shard295State shard295Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
