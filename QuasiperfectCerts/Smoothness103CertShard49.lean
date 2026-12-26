import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `49` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 10 leaves).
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

def shard49State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 97869,
    eDen := 57600,
    uNum := 97869,
    uDen := 57600,
    lNum := 2448880829131126713365445837650215112534027166682826339892488014906522146812440009554354953146211,
    lDen := 1441269699627289366199432539108243123354103216000406487229944685415139404517600585051461813249561,
    mask := 97,
    bit := 128 }

noncomputable def shard49Certs : BTree SubsetStraddleCert :=
  (bn 94660360 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (12, []), (2, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 52654856 ⟨[(2, []), (4, []), (2, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 0 8 [m8, m8] (sp 10 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov)))⟩
  (bn 46754568 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (6, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 39416584 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 91804424 ⟨[(10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (4, []), (2, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov))⟩
  (bn 74734344 ⟨[(10, [m3]), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 118874888 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 107713288 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 1 10 [m8, m8, (cp 73)] (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov) ov)⟩
  (bn 99142408 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (4, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 125420296 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (10, [(cp 19)]), (12, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov) ov)⟩ be be)))

theorem shard49_ok : checkFixedMaxPrimeShard 101 67 13 shard49State shard49Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
