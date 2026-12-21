import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `39` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 15 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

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

def shard39State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 11, 7, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 5,
    eNum := 485485,
    eDen := 276480,
    uNum := 3953235,
    uDen := 2257920,
    lNum := 2797310596379988392775460252220859,
    lDen := 1597727281615873727663315987640625,
    mask := 30,
    bit := 128 }

noncomputable def shard39Certs : BTree SubsetStraddleCert :=
  (bn 9211002 ⟨[(4, []), (4, []), (6, []), (6, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 6 [(cp 11)] st ov)⟩
  (bn 4924026 ⟨[(4, []), (4, []), (12, []), (30, []), (2, []), (4, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩
  (bn 2447482 ⟨[(2, []), (6, []), (30, []), (4, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 11)] st ov)⟩
  (bn 1401978 ⟨[(2, []), (6, []), (30, []), (4, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 71)] st ov) ov)⟩ be be)
  (bn 2631290 ⟨[(2, []), (4, []), (2, []), (22, []), (4, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩ be be))
  (bn 6170746 ⟨[(4, []), (2, []), (4, []), (6, []), (12, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 31), m8, m8, (cp 71)] st ov)))⟩
  (bn 5103738 ⟨[(4, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩ be be)
  (bn 8465018 ⟨[(4, []), (30, []), (2, []), (2, []), (4, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 3 6 [(cp 11)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 9 8 [m8, m8] st ov) ov)) ov)⟩ be be)))
  (bn 22978682 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 11 16 [(pm 31), m8, m8, (cp 71)] st ov) ov)⟩
  (bn 18361466 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 6 [(cp 11)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 9 16 [(cp 31), m8, m8, (cp 71)] st (sp 1 12 [(cp 11), (cp 7), (pm 37), (pm 23)] (sp 0 8 [m8, m8] (sp 10 8 [m8, m8] st ov) ov) ov))) ov)⟩
  (bn 14198906 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 31), m8, m8, (cp 71)] st (sp 2 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st (sp 11 8 [m8, m8] st ov))) (sp 10 16 [(cp 31), m8, m8, (cp 71)] (sp 2 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st ov) ov)))⟩ be be)
  (bn 20322426 ⟨[(2, []), (2, []), (2, []), (6, []), (12, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] st ov)⟩ be be))
  (bn 28350586 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] (sp 10 16 [(cp 31), m8, m8, (cp 71)] st (sp 3 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 11 8 [m8, m8] st ov))) (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 11 8 [m8, m8] st ov)) ov))) ov)⟩
  (bn 25308282 ⟨[(2, []), (4, []), (12, []), (2, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 6 [(cp 11)] st ov)⟩ be be)
  (bn 32704634 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (12, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 7 6 [(cp 11)] st (sp 11 16 [(cp 31), m8, m8, (cp 71)] (sp 4 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st (sp 3 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 12 8 [m8, m8] st ov)))) ov))⟩ be be))))

theorem shard39_ok : checkFixedMaxPrimeShard 97 67 11 shard39State shard39Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
