import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `44` (`B = 71`, 18 leaves).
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

def shard44State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [13, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 3,
    eNum := 455,
    eDen := 288,
    uNum := 3705,
    uDen := 2352,
    lNum := 5821321013481,
    lDen := 3695525640625,
    mask := 22,
    bit := 128 }

private noncomputable def s44l0 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (ssp 6 6 [(cp 5)] (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pr 6 [] ov, pc 47, pc 3]) (pi [pc 3, pc 41, pr 6 [] (sp 9 10 [(cp 29), (cp 7)] st ov)])) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 11, pc 5, pc 3]) (pi [pc 7, pr 4 [] (sp 9 10 [(cp 29), (cp 7)] st ov), pc 3, pc 5]))) (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 7, pc 23, pc 3, pc 29]) (pi [pr 4 [] (sp 9 10 [(cp 29), (cp 7)] (sp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov) ov), pc 5, pc 3, pc 7, pc 11])) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pr 2 [] (sp 9 10 [(cp 29), (cp 7)] (sp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov) ov), pc 3, pc 7, pc 5, pc 3]) (pi [pc 11, pc 3, pc 7, pc 47, pc 3, pr 6 [] (sp 9 10 [(cp 29), (cp 7)] st ov)]))))⟩
private noncomputable def s44l1 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 7, pr 2 [] (sp 7 6 [(cp 5)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 5, pr 6 [] (sp 7 6 [(cp 5)] st ov), pc 3, pr 2 [] (sp 7 6 [(cp 5)] st ov), pc 7, pc 3, pc 13, pr 2 [] (sp 7 6 [(cp 5)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3, pr 6 [] (sp 7 6 [(cp 5)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 5])⟩
private noncomputable def s44l2 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 13, pc 3])⟩
private noncomputable def s44l3 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cy 3 31), m8, m8, (cy 3 31)] st ov))])⟩
private noncomputable def s44l4 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 5, pc 3, pr 6 [] (sp 7 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pr 18 [] (sp 7 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] (sp 9 10 [(cp 29), (cp 7)] (sp 10 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 23), m8, m8, (cp 53)] st ov) ov) ov)) ov), pc 3, pc 5, pr 18 [] (sp 7 6 [(cp 5)] st ov), pc 3, pc 13, pr 30 [] (sp 7 6 [(cp 5)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), pc 3, pr 2 [] (sp 7 6 [(cp 5)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)))])⟩
private noncomputable def s44l5 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 5, pc 3, pr 4 [] (sp 7 6 [(cp 5)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))])⟩
private noncomputable def s44l6 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pr 16 [] (sp 7 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 181)] st ov) ov) ov)])⟩
private noncomputable def s44l7 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (ssp 6 6 [(cp 5)] (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3, pc 5]) (pi [pc 17, pr 6 [] (sp 9 10 [(cp 29), (cp 7)] st ov), pc 3])) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3, pc 23, pc 5]) (pi [pc 7, pc 3, pc 31]))) (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 5, pr 4 [] (sp 9 10 [(cp 29), (cp 7)] st ov), pc 3, pr 2 [] (sp 9 10 [(cp 29), (cp 7)] st (sp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st (sp 4 12 [m8, (cy 3 631), m8] st (sp 1 24 [m8, (cp 31), m8, (cy 13 79), m8, (cy 17 239), m8, (cp 43), m8] st ov))))]) (pi [pc 3, pr 6 [] (sp 9 10 [(cp 29), (cp 7)] st ov), pr 2 [] (sp 9 10 [(cp 29), (cp 7)] st ov)])) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 5, pc 11, pc 3, pr 2 [] (sp 9 10 [(cp 29), (cp 7)] st (sp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov))]) (pi [pc 11, pc 3, pr 2 [] (sp 9 10 [(cp 29), (cp 7)] st ov), pc 5]))))⟩
private noncomputable def s44l8 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 5, pc 3, pr 2 [] (sp 7 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 11, pc 3, pc 5, pr 16 [] (sp 7 6 [(cp 5)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov)))])⟩
private noncomputable def s44l9 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 5, pc 3, pc 13])⟩
private noncomputable def s44l10 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s44l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pr 6 [] (sp 7 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pr 2 [] (sp 7 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pc 3, pr 36 [] (sp 7 6 [(cp 5)] st ov), pc 7, pc 3, pc 11])⟩
private noncomputable def s44l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pr 2 [] (sp 7 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pr 2 [] (sp 7 6 [(cp 5)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))])⟩
private noncomputable def s44l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s44l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 5])⟩
private noncomputable def s44l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pr 6 [] (sp 7 6 [(cp 5)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)])⟩
private noncomputable def s44l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s44l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (6, []), (2, []), (6, [])], (pi [pc 3])⟩

noncomputable def shard44Certs : BTree SecondLargestSubsetCert :=
  (bn 908890 s44l9 (bn 769626 s44l4 (bn 519770 s44l2 (bn 515674 s44l1 (bn 507482 s44l0 be be) be) (bn 521818 s44l3 be be)) (bn 884314 s44l7 (bn 781914 s44l6 (bn 777818 s44l5 be be) be) (bn 900698 s44l8 be be))) (bn 978522 s44l14 (bn 966234 s44l12 (bn 949850 s44l11 (bn 912986 s44l10 be be) be) (bn 974426 s44l13 be be)) (bn 1007194 s44l16 (bn 999002 s44l15 be be) (bn 1047642 s44l17 be be))))

theorem shard44_ok :
    checkSecondLargestShard 103 204 103 13 shard44State shard44Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
