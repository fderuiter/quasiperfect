import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `42` (`B = 71`, 40 leaves).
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

def shard42State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 3,
    eNum := 385,
    eDen := 240,
    uNum := 3135,
    uDen := 1960,
    lNum := 56269749707632327744659,
    lDen := 35180261926797435765625,
    mask := 14,
    bit := 128 }

private noncomputable def s42l0 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 12 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pc 3, pc 5, pc 17, pc 3, pr 16 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 19, pc 3, pc 7, pr 16 [] (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 3, pc 23, pc 5, pc 3, pr 4 [] (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)))])⟩
private noncomputable def s42l1 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 5, pc 3, pr 16 [] (sp 6 6 [(cp 11)] st ov), pc 17])⟩
private noncomputable def s42l2 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s42l3 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 7, pr 12 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pc 3, pr 4 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 5, pc 3, pr 30 [] (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov))), pc 7])⟩
private noncomputable def s42l4 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 6 [] (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 11, pc 3])⟩
private noncomputable def s42l5 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s42l6 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 5, pc 11, pc 3, pr 10 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pr 4 [] (sp 6 6 [(cp 11)] st ov), pc 3, pc 17, pc 23, pc 3])⟩
private noncomputable def s42l7 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s42l8 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 30 [] (sp 6 6 [(cp 11)] st ov)])⟩
private noncomputable def s42l9 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s42l10 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 16 [] (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))])⟩
private noncomputable def s42l11 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 7])⟩
private noncomputable def s42l12 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s42l13 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 16 [] (sp 8 6 [(cp 11)] st (sp 6 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))])⟩
private noncomputable def s42l14 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 6 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pc 7, pc 3, pr 28 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 5, pc 3, pc 13, pr 12 [] (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 3, pc 5, pc 17, pc 3, pr 16 [] (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov))), pc 19])⟩
private noncomputable def s42l15 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3, pc 7, pc 17])⟩
private noncomputable def s42l16 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 5, pc 7])⟩
private noncomputable def s42l17 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 10 [] (sp 6 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)))])⟩
private noncomputable def s42l18 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 6 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 5])⟩
private noncomputable def s42l19 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3, pc 5])⟩
private noncomputable def s42l20 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s42l21 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s42l22 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 2 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)])⟩
private noncomputable def s42l23 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s42l24 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (pi [pr 10 [] (sp 8 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)])⟩
private noncomputable def s42l25 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 12 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pc 11])⟩
private noncomputable def s42l26 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 2 [] (sp 6 6 [(cp 11)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)])⟩
private noncomputable def s42l27 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s42l28 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 7])⟩
private noncomputable def s42l29 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [])⟩
private noncomputable def s42l30 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (pi [pr 2 [] ov])⟩
private noncomputable def s42l31 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (ssp 7 6 [(cp 11)] (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 19]) (pi [pr 2 [] ov])) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 5]) (pi [pr 2 [] (sp 9 12 [(cy 7 29), (cp 7), (cp 11)] st ov)]))) (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3]) (pi [pc 5])) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3]) (pi [pc 3]))))⟩
private noncomputable def s42l32 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 11 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pr 4 [] (sp 9 12 [(cp 29), (cp 7), (cp 11)] st (sp 5 12 [m8, (cy 3 631), m8] st ov))]) (pi [pc 11])) (ssp 11 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 3]) (pi [])))⟩
private noncomputable def s42l33 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3, pc 11, pc 7, pc 3])⟩
private noncomputable def s42l34 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 4 [] ov, pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cy 3 31), m8, m8, (cp 11)] st ov))])⟩
private noncomputable def s42l35 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s42l36 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [pc 5])⟩
private noncomputable def s42l37 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 12 [] ov, pc 3])⟩
private noncomputable def s42l38 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [])⟩
private noncomputable def s42l39 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (pi [pr 10 [] ov])⟩

noncomputable def shard42Certs : BTree SecondLargestSubsetCert :=
  (bn 712250 s42l20 (bn 474682 s42l10 (bn 388666 s42l5 (bn 257594 s42l2 (bn 253498 s42l1 (bn 245306 s42l0 be be) be) (bn 384570 s42l4 (bn 376378 s42l3 be be) be)) (bn 450106 s42l8 (bn 441914 s42l7 (bn 425530 s42l6 be be) be) (bn 454202 s42l9 be be))) (bn 638522 s42l15 (bn 523322 s42l13 (bn 499258 s42l12 (bn 482874 s42l11 be be) be) (bn 622138 s42l14 be be)) (bn 687674 s42l18 (bn 650810 s42l17 (bn 646714 s42l16 be be) be) (bn 704058 s42l19 be be)))) (bn 916538 s42l30 (bn 818746 s42l25 (bn 745018 s42l23 (bn 736826 s42l22 (bn 716346 s42l21 be be) be) (bn 785466 s42l24 be be)) (bn 867898 s42l28 (bn 843322 s42l27 (bn 835130 s42l26 be be) be) (bn 876090 s42l29 be be))) (bn 1030714 s42l35 (bn 1014330 s42l33 (bn 1013306 s42l32 (bn 981562 s42l31 be be) be) (bn 1029690 s42l34 be be)) (bn 1041978 s42l38 (bn 1038906 s42l37 (bn 1037882 s42l36 be be) be) (bn 1043002 s42l39 be be)))))

theorem shard42_ok :
    checkSecondLargestShard 103 204 103 13 shard42State shard42Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
