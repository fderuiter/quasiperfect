import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `116` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard116State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 13, 7, 101],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 2968693,
    eDen := 2073600,
    uNum := 53611103,
    uDen := 37454400,
    lNum := 1863695668443766170521419797604626103040271424966475078586429598677999341623546761573653830171,
    lDen := 1302113811193961801559149677626118587301755473769053523496028959057830954762479433303053966881,
    mask := 116,
    bit := 128 }

noncomputable def shard116Certs : BTree SubsetStraddleCert :=
  (bn 133955492 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (4, []), (30, [])], (sp 19 10 [(cp 29), (cp 19)] (sp 13 6 [(pm 5)] st (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 5 12 [(pm 5), (cp 7), (cp 37), (cp 23)] st (sp 4 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 0 8 [m8, m8] st (sp 15 10 [(cp 29), (cp 7)] st (sp 18 40 [(cp 61), m8, m8, (cp 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 53)] st (sp 10 12 [m8, (cp 19), m8] st ov))))) (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 0 8 [m8, m8] (sp 15 10 [(cp 29), (cp 7)] st ov) ov) ov))))) ov)⟩ be be)

theorem shard116_ok : checkFixedMaxPrimeShard 101 67 13 shard116State shard116Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
