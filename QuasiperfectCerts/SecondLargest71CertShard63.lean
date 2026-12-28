import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `63` (`B = 71`, 18 leaves).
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

def shard63State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 13, 11, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 13585,
    eDen := 8640,
    uNum := 13585,
    uDen := 8640,
    lNum := 1571668872853003525704741970031556644893146956081,
    lDen := 999587272292128826857863447159480444767758890625,
    mask := 90,
    bit := 128 }

private noncomputable def s63l0 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (ssp 6 6 [(cp 11)] (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (ssp 8 12 [(cp 29), (cp 19), (cp 11)] (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (pi [pc 3, pc 11, pc 13, pc 3, pc 5, pc 37, pc 3, pc 7, pc 181, pc 3, pc 53, pr 4 [] (sp 4 12 [m8, (cp 19), m8] st ov)]) (pi [pc 83, pc 3, pc 7, pc 5, pc 3, pc 31, pr 6 [] (sp 4 12 [m8, (cp 19), m8] st ov), pc 3, pc 5, pc 7, pc 3])) (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (pi [pc 3, pr 2 [] (sp 4 12 [m8, (cp 19), m8] st ov), pc 5, pc 3, pr 6 [] (sp 4 12 [m8, (cp 19), m8] st ov), pc 67, pc 3, pc 5, pc 61, pc 3, pc 13]) (pi [pr 2 [] (sp 4 12 [m8, (cp 19), m8] st ov), pc 3, pc 7, pc 47, pc 3, pr 4 [] (sp 4 12 [m8, (cp 19), m8] st ov), pc 5, pc 3, pc 19, pc 7, pc 3]))) (ssp 8 12 [(cp 29), (cp 19), (cp 11)] (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (ssp 3 12 [m8, (cp 19), m8] (pi [pc 5]) (pi [pc 7])) (ssp 3 12 [m8, (cp 19), m8] (pi [pr 4 [] (sp 13 22 [m8, m8] st ov)]) (pi [pc 313]))) (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (ssp 3 12 [m8, (cp 19), m8] (pi [pc 199]) (pi [pc 3])) (ssp 3 12 [m8, (cp 19), m8] (pi []) (pi [pc 3]))))) (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (ssp 8 12 [(cp 29), (cp 19), (cp 11)] (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (ssp 3 12 [m8, (cp 19), m8] (pi [pc 3]) (pi [])) (ssp 3 12 [m8, (cp 19), m8] (pi [pc 5]) (pi []))) (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (ssp 3 12 [m8, (cp 19), m8] (pi [pc 3]) (pi [])) (ssp 3 12 [m8, (cp 19), m8] (pi [pc 11]) (pi [pc 11])))) sov)) sov)⟩
private noncomputable def s63l1 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pr 40 [] (sp 7 6 [(cp 11)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pc 17, pc 3, pc 7, pr 12 [] (sp 7 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 3, pr 4 [] (sp 7 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov))), pc 5])⟩
private noncomputable def s63l2 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 3, pr 6 [] (sp 7 6 [(cp 11)] st ov)])⟩
private noncomputable def s63l3 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 13, pc 3])⟩
private noncomputable def s63l4 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 3, pc 5, pc 23, pc 3, pc 11, pr 2 [] (sp 7 6 [(cp 11)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pr 6 [] (sp 7 6 [(cp 11)] st ov), pc 7, pc 3, pr 28 [] (sp 7 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 5, pc 3, pc 13, pr 12 [] (sp 7 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)))])⟩
private noncomputable def s63l5 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pr 28 [] ov, pc 3, pc 7])⟩
private noncomputable def s63l6 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 5])⟩
private noncomputable def s63l7 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s63l8 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 3, pc 5, pr 16 [] (sp 7 6 [(cp 11)] (sp 5 16 [m8, m8, (cp 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pr 40 [] (sp 7 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 17, pc 3, pc 7])⟩
private noncomputable def s63l9 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 5, pc 13])⟩
private noncomputable def s63l10 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pr 12 [] ov])⟩
private noncomputable def s63l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [])⟩
private noncomputable def s63l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 3, pr 12 [] (sp 7 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))])⟩
private noncomputable def s63l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pc 3, pr 2 [] (sp 7 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st (sp 0 8 [(cy 5 71), (cy 7 701)] (sp 9 12 [(cp 29), (cp 19), (cp 11)] st ov) ov)) ov))])⟩
private noncomputable def s63l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s63l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [])⟩
private noncomputable def s63l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [])⟩
private noncomputable def s63l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (6, []), (16, []), (6, [])], (pi [pr 2 [] (sp 9 6 [(cp 11)] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)])⟩

noncomputable def shard63Certs : BTree SecondLargestSubsetCert :=
  (bn 900968 s63l9 (bn 753512 s63l4 (bn 515944 s63l2 (bn 507752 s63l1 (bn 491368 s63l0 be be) be) (bn 520040 s63l3 be be)) (bn 782184 s63l7 (bn 778088 s63l6 (bn 769896 s63l5 be be) be) (bn 884584 s63l8 be be))) (bn 974696 s63l14 (bn 950120 s63l12 (bn 913256 s63l11 (bn 909160 s63l10 be be) be) (bn 966504 s63l13 be be)) (bn 1007464 s63l16 (bn 999272 s63l15 be be) (bn 1047912 s63l17 be be))))

theorem shard63_ok :
    checkSecondLargestShard 103 204 103 13 shard63State shard63Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
