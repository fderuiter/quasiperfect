import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `35` (`B = 71`, 66 leaves).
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

def shard35State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [13, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 39,
    eDen := 24,
    uNum := 39,
    uDen := 24,
    lNum := 4168389146923,
    lDen := 2565164201769,
    mask := 17,
    bit := 128 }

private noncomputable def s35l0 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pc 29]) (pi [pr 4 [] (sp 9 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)]))⟩
private noncomputable def s35l1 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l2 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l3 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l4 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s35l5 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s35l6 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s35l7 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l8 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l9 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s35l10 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l11 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3, pr 6 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s35l12 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s35l13 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l14 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l15 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s35l16 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l17 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l18 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l19 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l20 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 11, pc 5])⟩
private noncomputable def s35l21 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3, pc 5, pr 40 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s35l22 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pr 8 [] ov])⟩
private noncomputable def s35l23 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s35l24 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l25 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s35l26 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s35l27 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s35l28 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l29 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l30 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s35l31 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l32 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 11, pc 13, pc 3, pc 5, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3])⟩
private noncomputable def s35l33 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3, pc 13, pr 8 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 24 [m8, (cy 17 1871), m8, (cp 13), m8] (sp 8 10 [(cp 29), (cy 3 7)] (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sp 4 12 [m8, m3, m8] (sp 1 24 [m8, m3, m8, (cy 13 79), m8, (cy 17 239), m8, m3, m8] st ov) ov) ov) ov) ov))])⟩
private noncomputable def s35l34 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s35l35 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s35l36 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l37 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s35l38 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l39 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s35l40 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l41 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 11, pc 3, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s35l42 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s35l43 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pr 2 [] ov])⟩
private noncomputable def s35l44 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s35l45 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s35l46 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l47 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l48 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l49 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l50 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pr 12 [] ov])⟩
private noncomputable def s35l51 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 11, pc 3, pc 13]) (pi [pr 4 [] (sp 10 24 [m8, (cy 17 1871), m8, (cp 13), m8] (sp 8 10 [(cp 29), (cy 3 7)] st ov) ov), pc 3]))⟩
private noncomputable def s35l52 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l53 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s35l54 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l55 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s35l56 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (4, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l57 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s35l58 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (30, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 3, pr 2 [] (sp 10 24 [m8, (cy 17 1871), m8, (cp 13), m8] (sp 8 10 [(cp 29), (cy 3 7)] (sp 6 6 [] st (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov)) ov) ov), pc 71, pc 3, pc 5, pc 7, pc 3, pr 4 [] (sp 10 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov), pc 31, pc 3, pc 13, pr 4 [] (sp 10 24 [m8, (cy 17 1871), m8, (cp 13), m8] st (sp 8 10 [(cp 29), (cy 3 7)] st (sp 6 6 [] st (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov))))])⟩
private noncomputable def s35l59 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s35l60 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s35l61 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l62 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l63 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (22, []), (4, []), (6, []), (12, [])], (pi [])⟩
private noncomputable def s35l64 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (6, []), (12, [])], (pi [pc 3, pr 16 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)])⟩
private noncomputable def s35l65 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (6, []), (12, [])], (pi [pc 3])⟩

noncomputable def shard35Certs : BTree SecondLargestSubsetCert :=
  (bn 751172 s35l33 (bn 351812 s35l16 (bn 212548 s35l8 (bn 163396 s35l4 (bn 122436 s35l2 (bn 114244 s35l1 (bn 97860 s35l0 be be) be) (bn 126532 s35l3 be be)) (bn 187972 s35l6 (bn 179780 s35l5 be be) (bn 192068 s35l7 be be))) (bn 310852 s35l12 (bn 261188 s35l10 (bn 220740 s35l9 be be) (bn 294468 s35l11 be be)) (bn 323140 s35l14 (bn 319044 s35l13 be be) (bn 343620 s35l15 be be)))) (bn 517700 s35l25 (bn 505412 s35l21 (bn 457796 s35l19 (bn 409156 s35l18 (bn 392260 s35l17 be be) be) (bn 490052 s35l20 be be)) (bn 513604 s35l23 (bn 506436 s35l22 be be) (bn 514628 s35l24 be be))) (bn 581188 s35l29 (bn 556612 s35l27 (bn 518724 s35l26 be be) (bn 572996 s35l28 be be)) (bn 654404 s35l31 (bn 605764 s35l30 be be) (bn 719428 s35l32 be be))))) (bn 948804 s35l50 (bn 882244 s35l42 (bn 776772 s35l38 (bn 768580 s35l36 (bn 767556 s35l35 (bn 752196 s35l34 be be) be) (bn 775748 s35l37 be be)) (bn 780868 s35l40 (bn 779844 s35l39 be be) (bn 850500 s35l41 be be))) (bn 906820 s35l46 (bn 898628 s35l44 (bn 883268 s35l43 be be) (bn 899652 s35l45 be be)) (bn 910916 s35l48 (bn 907844 s35l47 be be) (bn 947780 s35l49 be be)))) (bn 990788 s35l58 (bn 970308 s35l54 (bn 964164 s35l52 (bn 962116 s35l51 be be) (bn 965188 s35l53 be be)) (bn 973380 s35l56 (bn 972356 s35l55 be be) (bn 976452 s35l57 be be))) (bn 1005124 s35l62 (bn 996932 s35l60 (bn 994884 s35l59 be be) (bn 1003076 s35l61 be be)) (bn 1043524 s35l64 (bn 1019460 s35l63 be be) (bn 1045572 s35l65 be be))))))

theorem shard35_ok :
    checkSecondLargestShard 103 204 103 13 shard35State shard35Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
