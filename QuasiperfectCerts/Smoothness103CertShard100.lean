import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `100` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 11 leaves).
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

def shard100State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 13, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 2120495,
    eDen := 1382400,
    uNum := 38293645,
    uDen := 24969600,
    lNum := 12995301713807639084774669784725438207240107533388155929979134770360587340681717886574449467001,
    lDen := 8473772719660830133011959064101667191416047179359209206424594954301794530680441959750195015625,
    mask := 114,
    bit := 128 }

noncomputable def shard100Certs : BTree SubsetStraddleCert :=
  (bn 83279764 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] st (sp 3 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 8 [m8, m8] st ov)))))⟩
  (bn 64748436 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 31)] st ov) ov) ov)⟩
  (bn 64389012 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] st ov))) ov)⟩
  (bn 11501460 ⟨[(4, []), (2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 19), m8, m8, (cp 31)] st ov)))⟩ be be)
  be)
  (bn 79617940 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 19), m8, m8, (cp 31)] (sp 2 12 [(cp 5), (pm 7), (pm 37), (cp 23)] st ov) ov) ov))⟩
  (bn 70909844 ⟨[(2, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 14 16 [(cp 19), m8, m8, (cp 31)] st ov) ov) ov)⟩ be be)
  be))
  (bn 99596180 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 11 6 [(cp 5)] st ov)⟩
  (bn 95674260 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] st (sp 3 12 [(cp 5), (pm 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] st ov)))) ov)⟩
  (bn 84803476 ⟨[(2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 19), m8, m8, (cp 31)] (sp 0 8 [m8, m8] st ov) ov)) ov)⟩ be be)
  be)
  (bn 116895636 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 16 16 [(cp 19), m8, m8, (cp 71)] (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 0 8 [m8, m8] st ov))) (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 0 8 [m8, m8] st ov)) ov)) ov)⟩
  (bn 107921300 ⟨[(2, []), (2, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] (sp 15 16 [(cp 19), m8, m8, (cp 31)] (sp 3 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] st (sp 0 8 [m8, m8] st ov)) ov) ov) ov) ov)⟩ be be)
  be)))

theorem shard100_ok : checkFixedMaxPrimeShard 101 67 13 shard100State shard100Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
