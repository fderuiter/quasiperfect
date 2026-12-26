import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `94` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 4 leaves).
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

def shard94State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [13, 11, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 72215,
    eDen := 48000,
    uNum := 72215,
    uDen := 48000,
    lNum := 7027242297387171585039979839802469362446715357189857402420857575436172402790583713564771,
    lDen := 4670940292780354221755931614656298377071817337641599505586077152270582358287418144515625,
    mask := 26,
    bit := 128 }

noncomputable def shard94Certs : BTree SubsetStraddleCert :=
  (bn 99318992 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (30, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 11)] st ov)))⟩
  (bn 67040464 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (4, []), (6, []), (16, []), (6, []), (30, [])], (sp 12 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 16 16 [(cp 31), m8, m8, (cp 11)] st ov)))⟩
  (bn 50329808 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (6, []), (16, []), (6, []), (30, [])], (sp 12 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 16 16 [(cp 31), m8, m8, (cp 11)] st (sp 3 12 [(cp 5), (pm 7), (cp 37), (pm 23)] st (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov)))) ov)⟩ be be)
  be)
  (bn 115047632 ⟨[(2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (30, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 11)] st ov)) ov)⟩ be be))

theorem shard94_ok : checkFixedMaxPrimeShard 101 67 13 shard94State shard94Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
