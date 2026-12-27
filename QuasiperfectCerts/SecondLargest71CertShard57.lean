import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `57` (`B = 71`, 19 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SecondLargest.SecondLargest71Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private abbrev m8 := ExpWitness.mod8
private abbrev m3 := ExpWitness.mod3
private abbrev cp := ExpWitness.coprime
private abbrev pm := ExpWitness.primeMod8
private abbrev cy := UALBF.QPN.ReflectiveCertCore.ExpWitness.cyclotomic
private abbrev st := StraddleTree.starve
private abbrev ov := StraddleTree.overflow
private abbrev sp := StraddleTree.split
private abbrev pc := PCandidateCert.composite
private abbrev pr := PCandidateCert.primeRefute
private abbrev sst := SecondLargestTree.starve
private abbrev sov := SecondLargestTree.overflow
private abbrev pi := SecondLargestTree.pInterval
private abbrev ssp := SecondLargestTree.split
private abbrev bn := @BTree.node SecondLargestSubsetCert
private abbrev be : BTree SecondLargestSubsetCert := BTree.empty

def shard57State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [13, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 455,
    eDen := 288,
    uNum := 455,
    uDen := 288,
    lNum := 286061757171233,
    lDen := 181080756390625,
    mask := 22,
    bit := 128 }

private noncomputable def s57l0 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pc 3, pr 10 [] (sp 10 10 [(cp 29), (cp 37)] st (sp 6 6 [(cp 5)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)))])⟩
private noncomputable def s57l1 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s57l2 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (ssp 10 10 [(cp 29), (pm 37)] (ssp 6 6 [(cp 5)] (pi [pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 29, pc 3, pc 5, pc 7, pc 3, pc 23, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3]) (pi [pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 5, pc 3, pc 11, pc 13, pc 3, pc 5, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st (sp 9 10 [(cp 29), (cp 7)] st ov)))])) (ssp 6 6 [(cp 5)] (pi [pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 7, pc 3, pc 19, pc 5, pc 3, pc 29, pc 17]) (pi [pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 11, pc 3, pc 7, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3, pc 13, pc 5, pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))])))⟩
private noncomputable def s57l3 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pc 3, pc 5])⟩
private noncomputable def s57l4 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (4, []), (6, []), (4, []), (6, [])], (pi [pr 10 [] (sp 11 10 [(cy 7 29), (cp 37)] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] (sp 9 10 [(cy 7 29), (cp 7)] st ov) ov) ov) ov) ov)])⟩
private noncomputable def s57l5 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pr 22 [] (sp 11 10 [(cp 29), (pm 37)] (sp 7 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov) ov), pc 3, pc 13, pr 4 [] (sp 11 10 [(cp 29), (pm 37)] (sp 7 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)) ov), pc 3, pr 2 [] (sp 11 10 [(cp 29), (pm 37)] st (sp 7 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), pc 5, pc 3, pr 16 [] (sp 11 10 [(cp 29), (pm 37)] st (sp 7 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))))])⟩
private noncomputable def s57l6 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pc 5])⟩
private noncomputable def s57l7 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (ssp 10 10 [(cp 29), (cp 37)] (ssp 6 6 [(cp 5)] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pr 2 [] ov]) (pi [pc 5])) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 5]) (pi [pc 29]))) (ssp 6 6 [(cp 5)] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3]) (pi [pc 3])) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3]) (pi [pc 5]))))⟩
private noncomputable def s57l8 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pr 28 [] ov, pc 3, pr 2 [] (sp 11 10 [(cp 29), (pm 37)] (sp 7 6 [(cp 5)] st ov) ov), pr 16 [] (sp 11 10 [(cp 29), (pm 37)] (sp 7 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))) ov), pc 3, pr 6 [] (sp 11 10 [(cp 29), (pm 37)] st (sp 7 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))), pc 11])⟩
private noncomputable def s57l9 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s57l10 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (ssp 10 10 [(cp 29), (cp 37)] (ssp 6 6 [(cp 5)] (pi [pc 3, pc 7, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 5, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 7]) (pi [pc 13, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 5, pc 3, pc 19, pc 11, pc 3])) (ssp 6 6 [(cp 5)] (pi [pc 3, pc 5, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 7, pc 13, pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 17]) (pi [pc 11, pc 5, pc 3, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 5, pc 19, pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))])))⟩
private noncomputable def s57l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pc 13, pc 3, pc 11, pr 2 [] (sp 11 10 [(cp 29), (cp 37)] (sp 7 6 [(cp 5)] st (sp 12 22 [(cp 31), m8, m8, (cp 31), (cp 409), m8, m8] st ov)) ov), pc 3, pc 7, pc 5, pc 3, pr 12 [] (sp 11 10 [(cp 29), (cp 37)] st (sp 7 6 [(cp 5)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)))])⟩
private noncomputable def s57l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pr 16 [] (sp 11 10 [(cp 29), (pm 37)] (sp 7 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov) ov), pc 3, pr 30 [] (sp 11 10 [(cp 29), (pm 37)] st (sp 7 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))))])⟩
private noncomputable def s57l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pr 4 [] ov, pc 5, pc 3, pr 16 [] (sp 11 10 [(cp 29), (cp 37)] st (sp 7 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)), pr 2 [] (sp 11 10 [(cp 29), (cp 37)] st (sp 7 6 [(cp 5)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)))])⟩
private noncomputable def s57l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pc 7, pc 5, pc 3])⟩
private noncomputable def s57l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pr 16 [] (sp 11 10 [(cp 29), (pm 37)] (sp 7 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov) ov), pc 7])⟩
private noncomputable def s57l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pc 5])⟩
private noncomputable def s57l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (2, []), (22, []), (4, []), (6, []), (4, []), (6, [])], (pi [pr 2 [] ov, pc 3])⟩
private noncomputable def s57l18 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (6, []), (4, []), (6, [])], (pi [pr 2 [] ov, pr 16 [] (sp 12 10 [(cp 29), (cp 37)] (sp 9 6 [(cp 5)] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov) ov), pc 3, pr 6 [] (sp 12 10 [(cp 29), (cp 37)] (sp 9 6 [(cp 5)] st (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov))) ov), pc 11, pc 3, pc 17])⟩

noncomputable def shard57Certs : BTree SecondLargestSubsetCert :=
  (bn 915032 s57l9 (bn 522840 s57l4 (bn 519768 s57l2 (bn 196184 s57l1 (bn 130648 s57l0 be be) be) (bn 521816 s57l3 be be)) (bn 908888 s57l7 (bn 783960 s57l6 (bn 781912 s57l5 be be) be) (bn 912984 s57l8 be be))) (bn 1007192 s57l14 (bn 978520 s57l12 (bn 974424 s57l11 (bn 966232 s57l10 be be) be) (bn 999000 s57l13 be be)) (bn 1027672 s57l17 (bn 1023576 s57l16 (bn 1011288 s57l15 be be) be) (bn 1047640 s57l18 be be))))

theorem shard57_ok :
    checkSecondLargestShard 103 204 103 13 shard57State shard57Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
