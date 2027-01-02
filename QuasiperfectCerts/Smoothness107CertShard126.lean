import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `126` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 21 leaves).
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

def shard126State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 15505105,
    eDen := 8616960,
    uNum := 2280032205,
    uDen := 1271091360,
    lNum := 54142822934789270513560076343205809,
    lDen := 30184410937188998323843844494515625,
    mask := 174,
    bit := 256 }

noncomputable def shard126Certs : BTree SubsetStraddleCert :=
  (bn 113289964 ⟨[(2, []), (4, []), (2, []), (2, []), (2, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 16 [(cp 31), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 6 12 [(pm 29), (cp 7), (cp 11)] st ov)) ov))) ov)) ov)⟩
  (bn 68266732 ⟨[(2, []), (6, []), (4, []), (2, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 6 [(cp 5)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(cp 31), m8, m8, (cp 11)] st ov)))⟩
  (bn 35810028 ⟨[(4, []), (4, []), (6, []), (30, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 6 [(cp 5)] st ov)⟩
  (bn 27626220 ⟨[(4, []), (2, []), (4, []), (30, []), (4, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩
  (bn 4573932 ⟨[(2, []), (30, []), (4, []), (2, []), (30, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩ be be)
  be)
  (bn 44055276 ⟨[(4, []), (2, []), (4, []), (2, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 11)] st (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 10 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))))⟩
  (bn 39471852 ⟨[(4, []), (2, []), (6, []), (12, []), (6, []), (30, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st ov))⟩ be be)
  be))
  (bn 105650924 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 99125996 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (12, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩
  (bn 79174380 ⟨[(2, []), (2, []), (4, []), (6, []), (12, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be)
  be)
  (bn 111287020 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 11 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov) ov)⟩ be be)))
  (bn 387091180 ⟨[(30, []), (2, []), (4, []), (4, []), (6, []), (6, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩
  (bn 210316012 ⟨[(2, []), (2, []), (2, []), (12, []), (4, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 31), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 0 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov))) ov)⟩
  (bn 201382636 ⟨[(2, []), (2, []), (2, []), (30, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩
  (bn 120457964 ⟨[(2, []), (4, []), (4, []), (4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] (sp 0 8 [m8, m8] st (sp 12 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)⟩ be be)
  be)
  (bn 340339436 ⟨[(30, []), (2, []), (2, []), (12, []), (4, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 31), m8, m8, (cp 11)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 1 8 [m8, m8] st (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov) ov))⟩
  (bn 223644396 ⟨[(2, []), (2, []), (4, []), (2, []), (6, []), (30, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩ be be)
  be))
  (bn 507595500 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (30, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] (sp 4 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] st (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) (sp 1 8 [m8, m8] (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov))) ov)⟩
  (bn 461908716 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (12, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩
  (bn 434121452 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩ be be)
  be)
  (bn 530647788 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (4, []), (4, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 12 16 [(pm 31), m8, m8, (cp 11)] st (sp 5 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 1 8 [m8, m8] (sp 13 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov))))⟩ be be))))

theorem shard126_ok : checkFixedMaxPrimeShard 103 71 13 shard126State shard126Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
