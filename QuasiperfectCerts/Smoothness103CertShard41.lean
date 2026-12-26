import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `41` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard41State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1272297,
    eDen := 691200,
    uNum := 22976187,
    uDen := 12484800,
    lNum := 530405391914423807304186193244663102079859267903498836173165585616477198560502734738598879297731,
    lDen := 288211855866193358509952546367056263287893473858933599991775562694982399179478064354022616915121,
    mask := 113,
    bit := 128 }

noncomputable def shard41Certs : BTree SubsetStraddleCert :=
  (bn 50350988 ⟨[(2, []), (4, []), (2, []), (22, []), (16, []), (2, []), (6, []), (12, []), (30, [])], (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)

theorem shard41_ok : checkFixedMaxPrimeShard 101 67 13 shard41State shard41Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
