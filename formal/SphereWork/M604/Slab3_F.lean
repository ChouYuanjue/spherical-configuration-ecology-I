import SphereWork.M604.QPolys
import SphereWork.M604.Helpers

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S3_Ctot : ℤ := 41546679340012337627136000000
def S3_Cbase : ℤ := 692444655666872293785600000
lemma S3_Ctot_pos : (0 : ℝ) < (S3_Ctot : ℝ) := by unfold S3_Ctot; norm_num
lemma S3_Cbase_pos : (0 : ℝ) < (S3_Cbase : ℝ) := by unfold S3_Cbase; norm_num
lemma S3_Ctot_eq : (S3_Ctot : ℝ) = 60 * (S3_Cbase : ℝ) := by
  unfold S3_Ctot S3_Cbase; norm_num

private def S3_FP0_den : ℤ := 1152921504606846976
private def S3_FP0_W : ℤ := 18014398509481984
private def S3_FP0_sc : ℤ := 600600000
private def S3_FP0_dk : List ℤ := [1795996644522716037120, 22873426187232651247616, 231660312599724032, 147543118808350720, 365530696099299328, 445075854289010688]
private def S3_FP0_M0 : List ℤ := [6851990533985705, -984064663722673, 10472927162875174, -10708246073866466, -31428297257699760, -57363155865193376]
private def S3_FP0_M1 : List ℤ := [-984064663722673, 87397348775749200, -21212868238481056, -32530297462018248, 27168248435996036, 31379424778278812]
private def S3_FP0_M2 : List ℤ := [10472927162875174, -21212868238481056, 20462566190465056, -8674490007615440, -53160662897995424, -92917162524452640]
private def S3_FP0_M3 : List ℤ := [-10708246073866466, -32530297462018248, -8674490007615440, 30040449531565500, 40278065863650936, 80625682631427472]
private def S3_FP0_M4 : List ℤ := [-31428297257699760, 27168248435996036, -53160662897995424, 40278065863650936, 150057015259711488, 269156441223444352]
private def S3_FP0_M5 : List ℤ := [-57363155865193376, 31379424778278812, -92917162524452640, 80625682631427472, 269156441223444352, 486441510895262016]
private def S3_FP0_B0 : List ℤ := [262144]
private def S3_FP0_B1 : List ℤ := [-37653, 262144]
private def S3_FP0_B2 : List ℤ := [400721, -59211, 262144]
private def S3_FP0_B3 : List ℤ := [-409725, -102353, -197573, 262144]
private def S3_FP0_B4 : List ℤ := [-1202528, 68060, -435984, 189014, 262144]
private def S3_FP0_B5 : List ℤ := [-2194863, 69521, -1000564, 353434, 292743, 262144]
private def S3_FP0_Ms : List (List ℤ) := [S3_FP0_M0, S3_FP0_M1, S3_FP0_M2, S3_FP0_M3, S3_FP0_M4, S3_FP0_M5]
private def S3_FP0_Bs : List (List ℤ) := [S3_FP0_B0, S3_FP0_B1, S3_FP0_B2, S3_FP0_B3, S3_FP0_B4, S3_FP0_B5]
private def S3_FP0_MList : List Mon4 := matToM S3_FP0_Ms

private theorem S3_FP0_meta_ok :
    (decide (0 < S3_FP0_den) && decide (0 < S3_FP0_W) &&
      (S3_FP0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FP0_Ms.length = 6) && decide (S3_FP0_Bs.length = 6) &&
      sqMatOK 6 S3_FP0_Ms && symMat 6 S3_FP0_Ms &&
      rowBatchOK S3_FP0_W S3_FP0_Bs S3_FP0_dk 0 S3_FP0_Ms S3_FP0_Bs) = true := by decide +kernel

private lemma S3_FP0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S3_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP0_den : ℝ) * w a * w b :=
  fBlock_psd S3_FP0_meta_ok w

noncomputable def S3_FP0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S3_FP0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FP0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FP0_sym (a b : ℝ) :
    S3_FP0_val a b = S3_FP0_val b a := by
  have hm := S3_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FP0_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S3_FP0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S3_FP0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FP0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FP0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FP0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FP0_evalM (u v t : ℝ) :
    (S3_FP0_sc : ℝ) * evalM u v t S3_FP0_MList =
      (S3_Cbase : ℝ) * S3_FP0_val u v := by
  have hm := S3_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FP0_MList]
  rw [evalM_matToM u v t S3_FP0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FP0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FP0_sc : ℝ) * (S3_FP0_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FP0_sc S3_FP0_den S3_Cbase; norm_num
  dsimp [S3_FP0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FP0_sc : ℝ) * ((((S3_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FP0_sc : ℝ) * (S3_FP0_den : ℝ) *
          ((((S3_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FP1_den : ℤ := 2305843009213693952
private def S3_FP1_W : ℤ := 73786976294838206464
private def S3_FP1_sc : ℤ := 300300000
private def S3_FP1_dk : List ℤ := [752146292200159041290240, 754333325360530823577600, 749141803853988767989760, 17670481315020931072, 2772060091065565184]
private def S3_FP1_M0 : List ℤ := [179327264352977024, -36441750637935664, -68745372201186504, 8316563367577567, 13998956292187380]
private def S3_FP1_M1 : List ℤ := [-36441750637935664, 187254222056318592, 20369089137419052, -272789387259162752, -292890643010611328]
private def S3_FP1_M2 : List ℤ := [-68745372201186504, 20369089137419052, 205192491234766528, 458652250371375296, 341264508777254400]
private def S3_FP1_M3 : List ℤ := [8316563367577567, -272789387259162752, 458652250371375296, 1653654839254596608, 1380129643544124672]
private def S3_FP1_M4 : List ℤ := [13998956292187380, -292890643010611328, 341264508777254400, 1380129643544124672, 1182231638528586240]
private def S3_FP1_B0 : List ℤ := [4194304]
private def S3_FP1_B1 : List ℤ := [-852348, 4194304]
private def S3_FP1_B2 : List ℤ := [-1607907, 149233, 4194304]
private def S3_FP1_B3 : List ℤ := [194519, -6322444, 11071966, 4194304]
private def S3_FP1_B4 : List ℤ := [327426, -6764305, 8382321, 3192450, 4194304]
private def S3_FP1_Ms : List (List ℤ) := [S3_FP1_M0, S3_FP1_M1, S3_FP1_M2, S3_FP1_M3, S3_FP1_M4]
private def S3_FP1_Bs : List (List ℤ) := [S3_FP1_B0, S3_FP1_B1, S3_FP1_B2, S3_FP1_B3, S3_FP1_B4]
private def S3_FP1_MList : List Mon4 := matToM S3_FP1_Ms

private theorem S3_FP1_meta_ok :
    (decide (0 < S3_FP1_den) && decide (0 < S3_FP1_W) &&
      (S3_FP1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FP1_Ms.length = 5) && decide (S3_FP1_Bs.length = 5) &&
      sqMatOK 5 S3_FP1_Ms && symMat 5 S3_FP1_Ms &&
      rowBatchOK S3_FP1_W S3_FP1_Bs S3_FP1_dk 0 S3_FP1_Ms S3_FP1_Bs) = true := by decide +kernel

private lemma S3_FP1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S3_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP1_den : ℝ) * w a * w b :=
  fBlock_psd S3_FP1_meta_ok w

noncomputable def S3_FP1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S3_FP1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FP1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FP1_sym (a b : ℝ) :
    S3_FP1_val a b = S3_FP1_val b a := by
  have hm := S3_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FP1_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S3_FP1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S3_FP1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FP1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FP1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FP1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FP1_evalM (u v t : ℝ) :
    (S3_FP1_sc : ℝ) * evalM u v t S3_FP1_MList =
      (S3_Cbase : ℝ) * S3_FP1_val u v := by
  have hm := S3_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FP1_MList]
  rw [evalM_matToM u v t S3_FP1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FP1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FP1_sc : ℝ) * (S3_FP1_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FP1_sc S3_FP1_den S3_Cbase; norm_num
  dsimp [S3_FP1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FP1_sc : ℝ) * ((((S3_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FP1_sc : ℝ) * (S3_FP1_den : ℝ) *
          ((((S3_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FP2_den : ℤ := 4611686018427387904
private def S3_FP2_W : ℤ := 18014398509481984
private def S3_FP2_sc : ℤ := 150150000
private def S3_FP2_dk : List ℤ := [33414490928429532184576, 208173406102618112, 1107271134516084736, 820288787299958784]
private def S3_FP2_M0 : List ℤ := [127469395357144400, -23552826058203012, -50862380241477472, 42483702502136040]
private def S3_FP2_M1 : List ℤ := [-23552826058203012, 4356044702908149, 9397871218748696, -7850741294089560]
private def S3_FP2_M2 : List ℤ := [-50862380241477472, 9397871218748696, 20303028157829428, -16945985710337840]
private def S3_FP2_M3 : List ℤ := [42483702502136040, -7850741294089560, -16945985710337840, 14174644699399294]
private def S3_FP2_B0 : List ℤ := [262144]
private def S3_FP2_B1 : List ℤ := [-48438, 262144]
private def S3_FP2_B2 : List ℤ := [-104602, -109212, 262144]
private def S3_FP2_B3 : List ℤ := [87371, -239933, 362142, 262144]
private def S3_FP2_Ms : List (List ℤ) := [S3_FP2_M0, S3_FP2_M1, S3_FP2_M2, S3_FP2_M3]
private def S3_FP2_Bs : List (List ℤ) := [S3_FP2_B0, S3_FP2_B1, S3_FP2_B2, S3_FP2_B3]
private def S3_FP2_MList : List Mon4 := matToM S3_FP2_Ms

private theorem S3_FP2_meta_ok :
    (decide (0 < S3_FP2_den) && decide (0 < S3_FP2_W) &&
      (S3_FP2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FP2_Ms.length = 4) && decide (S3_FP2_Bs.length = 4) &&
      sqMatOK 4 S3_FP2_Ms && symMat 4 S3_FP2_Ms &&
      rowBatchOK S3_FP2_W S3_FP2_Bs S3_FP2_dk 0 S3_FP2_Ms S3_FP2_Bs) = true := by decide +kernel

private lemma S3_FP2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S3_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP2_den : ℝ) * w a * w b :=
  fBlock_psd S3_FP2_meta_ok w

noncomputable def S3_FP2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S3_FP2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FP2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FP2_sym (a b : ℝ) :
    S3_FP2_val a b = S3_FP2_val b a := by
  have hm := S3_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FP2_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S3_FP2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S3_FP2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FP2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FP2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FP2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FP2_evalM (u v t : ℝ) :
    (S3_FP2_sc : ℝ) * evalM u v t S3_FP2_MList =
      (S3_Cbase : ℝ) * S3_FP2_val u v := by
  have hm := S3_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FP2_MList]
  rw [evalM_matToM u v t S3_FP2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FP2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FP2_sc : ℝ) * (S3_FP2_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FP2_sc S3_FP2_den S3_Cbase; norm_num
  dsimp [S3_FP2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FP2_sc : ℝ) * ((((S3_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FP2_sc : ℝ) * (S3_FP2_den : ℝ) *
          ((((S3_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FP3_den : ℤ := 4611686018427387904
private def S3_FP3_W : ℤ := 4398046511104
private def S3_FP3_sc : ℤ := 150150000
private def S3_FP3_dk : List ℤ := [540130674394529464320, 42177257849634947072, 799104277057634304]
private def S3_FP3_M0 : List ℤ := [32970188287300880, -13749772018395186, 9292169168361128]
private def S3_FP3_M1 : List ℤ := [-13749772018395186, 8312242037731443, 15175101932645458]
private def S3_FP3_M2 : List ℤ := [9292169168361128, 15175101932645458, 143652394489759680]
private def S3_FP3_B0 : List ℤ := [16384]
private def S3_FP3_B1 : List ℤ := [-6833, 16384]
private def S3_FP3_B2 : List ℤ := [4618, 121247, 16384]
private def S3_FP3_Ms : List (List ℤ) := [S3_FP3_M0, S3_FP3_M1, S3_FP3_M2]
private def S3_FP3_Bs : List (List ℤ) := [S3_FP3_B0, S3_FP3_B1, S3_FP3_B2]
private def S3_FP3_MList : List Mon4 := matToM S3_FP3_Ms

private theorem S3_FP3_meta_ok :
    (decide (0 < S3_FP3_den) && decide (0 < S3_FP3_W) &&
      (S3_FP3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FP3_Ms.length = 3) && decide (S3_FP3_Bs.length = 3) &&
      sqMatOK 3 S3_FP3_Ms && symMat 3 S3_FP3_Ms &&
      rowBatchOK S3_FP3_W S3_FP3_Bs S3_FP3_dk 0 S3_FP3_Ms S3_FP3_Bs) = true := by decide +kernel

private lemma S3_FP3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S3_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP3_den : ℝ) * w a * w b :=
  fBlock_psd S3_FP3_meta_ok w

noncomputable def S3_FP3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S3_FP3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FP3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FP3_sym (a b : ℝ) :
    S3_FP3_val a b = S3_FP3_val b a := by
  have hm := S3_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FP3_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S3_FP3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S3_FP3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FP3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FP3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FP3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FP3_evalM (u v t : ℝ) :
    (S3_FP3_sc : ℝ) * evalM u v t S3_FP3_MList =
      (S3_Cbase : ℝ) * S3_FP3_val u v := by
  have hm := S3_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FP3_MList]
  rw [evalM_matToM u v t S3_FP3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FP3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FP3_sc : ℝ) * (S3_FP3_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FP3_sc S3_FP3_den S3_Cbase; norm_num
  dsimp [S3_FP3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FP3_sc : ℝ) * ((((S3_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FP3_sc : ℝ) * (S3_FP3_den : ℝ) *
          ((((S3_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FP4_den : ℤ := 18446744073709551616
private def S3_FP4_W : ℤ := 4398046511104
private def S3_FP4_sc : ℤ := 37537500
private def S3_FP4_dk : List ℤ := [47604109959058464, 47707600347800936]
private def S3_FP4_M0 : List ℤ := [15818245141090, -1099391856]
private def S3_FP4_M1 : List ℤ := [-1099391856, 15824562109125]
private def S3_FP4_B0 : List ℤ := [16384]
private def S3_FP4_B1 : List ℤ := [-6, 16384]
private def S3_FP4_Ms : List (List ℤ) := [S3_FP4_M0, S3_FP4_M1]
private def S3_FP4_Bs : List (List ℤ) := [S3_FP4_B0, S3_FP4_B1]
private def S3_FP4_MList : List Mon4 := matToM S3_FP4_Ms

private theorem S3_FP4_meta_ok :
    (decide (0 < S3_FP4_den) && decide (0 < S3_FP4_W) &&
      (S3_FP4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FP4_Ms.length = 2) && decide (S3_FP4_Bs.length = 2) &&
      sqMatOK 2 S3_FP4_Ms && symMat 2 S3_FP4_Ms &&
      rowBatchOK S3_FP4_W S3_FP4_Bs S3_FP4_dk 0 S3_FP4_Ms S3_FP4_Bs) = true := by decide +kernel

private lemma S3_FP4_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S3_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP4_den : ℝ) * w a * w b :=
  fBlock_psd S3_FP4_meta_ok w

noncomputable def S3_FP4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S3_FP4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FP4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FP4_sym (a b : ℝ) :
    S3_FP4_val a b = S3_FP4_val b a := by
  have hm := S3_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FP4_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S3_FP4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S3_FP4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FP4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FP4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FP4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FP4_evalM (u v t : ℝ) :
    (S3_FP4_sc : ℝ) * evalM u v t S3_FP4_MList =
      (S3_Cbase : ℝ) * S3_FP4_val u v := by
  have hm := S3_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FP4_MList]
  rw [evalM_matToM u v t S3_FP4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FP4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FP4_sc : ℝ) * (S3_FP4_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FP4_sc S3_FP4_den S3_Cbase; norm_num
  dsimp [S3_FP4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FP4_sc : ℝ) * ((((S3_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FP4_sc : ℝ) * (S3_FP4_den : ℝ) *
          ((((S3_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FP5_den : ℤ := 18446744073709551616
private def S3_FP5_W : ℤ := 4398046511104
private def S3_FP5_sc : ℤ := 37537500
private def S3_FP5_dk : List ℤ := [47600877217715232]
private def S3_FP5_M0 : List ℤ := [15818047830217]
private def S3_FP5_B0 : List ℤ := [16384]
private def S3_FP5_Ms : List (List ℤ) := [S3_FP5_M0]
private def S3_FP5_Bs : List (List ℤ) := [S3_FP5_B0]
private def S3_FP5_MList : List Mon4 := matToM S3_FP5_Ms

private theorem S3_FP5_meta_ok :
    (decide (0 < S3_FP5_den) && decide (0 < S3_FP5_W) &&
      (S3_FP5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FP5_Ms.length = 1) && decide (S3_FP5_Bs.length = 1) &&
      sqMatOK 1 S3_FP5_Ms && symMat 1 S3_FP5_Ms &&
      rowBatchOK S3_FP5_W S3_FP5_Bs S3_FP5_dk 0 S3_FP5_Ms S3_FP5_Bs) = true := by decide +kernel

private lemma S3_FP5_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S3_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP5_den : ℝ) * w a * w b :=
  fBlock_psd S3_FP5_meta_ok w

noncomputable def S3_FP5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S3_FP5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FP5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FP5_sym (a b : ℝ) :
    S3_FP5_val a b = S3_FP5_val b a := by
  have hm := S3_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FP5_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S3_FP5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S3_FP5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FP5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FP5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FP5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FP5_evalM (u v t : ℝ) :
    (S3_FP5_sc : ℝ) * evalM u v t S3_FP5_MList =
      (S3_Cbase : ℝ) * S3_FP5_val u v := by
  have hm := S3_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FP5_MList]
  rw [evalM_matToM u v t S3_FP5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FP5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FP5_sc : ℝ) * (S3_FP5_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FP5_sc S3_FP5_den S3_Cbase; norm_num
  dsimp [S3_FP5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FP5_sc : ℝ) * ((((S3_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FP5_sc : ℝ) * (S3_FP5_den : ℝ) *
          ((((S3_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FP5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FR0_den : ℤ := 4611686018427387904
private def S3_FR0_W : ℤ := 18014398509481984
private def S3_FR0_sc : ℤ := 150150000
private def S3_FR0_dk : List ℤ := [894854697306520813568, 19876594390411954356224, 32288837568319979520, 427650179894607872, 737679909219991552, 338196660947517440]
private def S3_FR0_M0 : List ℤ := [3416827947159771, 14954886194564212, 21333364205621228, 3103448688779698, -34821519613429616, -35822067880309428]
private def S3_FR0_M1 : List ℤ := [14954886194564212, 141343361374062128, -4666752414489600, 66641852603060720, -46458026230192488, -50801107592502208]
private def S3_FR0_M2 : List ℤ := [21333364205621228, -4666752414489600, 260442944782697824, -49273656126814952, -355083083417456128, -361394273149956224]
private def S3_FR0_M3 : List ℤ := [3103448688779698, 66641852603060720, -49273656126814952, 39939894928499896, 42591246456639480, 41710138066133352]
private def S3_FR0_M4 : List ℤ := [-34821519613429616, -46458026230192488, -355083083417456128, 42591246456639480, 503878132374022528, 514144282521536448]
private def S3_FR0_M5 : List ℤ := [-35822067880309428, -50801107592502208, -361394273149956224, 41710138066133352, 514144282521536448, 524712404379023104]
private def S3_FR0_B0 : List ℤ := [262144]
private def S3_FR0_B1 : List ℤ := [1148446, 262144]
private def S3_FR0_B2 : List ℤ := [1638274, -339257, 262144]
private def S3_FR0_B3 : List ℤ := [238326, 183395, -40138, 262144]
private def S3_FR0_B4 : List ℤ := [-2674084, 366800, -345045, 155322, 262144]
private def S3_FR0_B5 : List ℤ := [-2750920, 366939, -358020, 60561, 160664, 262144]
private def S3_FR0_Ms : List (List ℤ) := [S3_FR0_M0, S3_FR0_M1, S3_FR0_M2, S3_FR0_M3, S3_FR0_M4, S3_FR0_M5]
private def S3_FR0_Bs : List (List ℤ) := [S3_FR0_B0, S3_FR0_B1, S3_FR0_B2, S3_FR0_B3, S3_FR0_B4, S3_FR0_B5]
private def S3_FR0_MList : List Mon4 := matToM S3_FR0_Ms

private theorem S3_FR0_meta_ok :
    (decide (0 < S3_FR0_den) && decide (0 < S3_FR0_W) &&
      (S3_FR0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FR0_Ms.length = 6) && decide (S3_FR0_Bs.length = 6) &&
      sqMatOK 6 S3_FR0_Ms && symMat 6 S3_FR0_Ms &&
      rowBatchOK S3_FR0_W S3_FR0_Bs S3_FR0_dk 0 S3_FR0_Ms S3_FR0_Bs) = true := by decide +kernel

private lemma S3_FR0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S3_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR0_den : ℝ) * w a * w b :=
  fBlock_psd S3_FR0_meta_ok w

noncomputable def S3_FR0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S3_FR0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FR0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FR0_sym (a b : ℝ) :
    S3_FR0_val a b = S3_FR0_val b a := by
  have hm := S3_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FR0_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S3_FR0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S3_FR0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FR0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FR0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FR0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FR0_evalM (u v t : ℝ) :
    (S3_FR0_sc : ℝ) * evalM u v t S3_FR0_MList =
      (S3_Cbase : ℝ) * S3_FR0_val u v := by
  have hm := S3_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FR0_MList]
  rw [evalM_matToM u v t S3_FR0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FR0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FR0_sc : ℝ) * (S3_FR0_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FR0_sc S3_FR0_den S3_Cbase; norm_num
  dsimp [S3_FR0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FR0_sc : ℝ) * ((((S3_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FR0_sc : ℝ) * (S3_FR0_den : ℝ) *
          ((((S3_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FR1_den : ℤ := 2305843009213693952
private def S3_FR1_W : ℤ := 18014398509481984
private def S3_FR1_sc : ℤ := 300300000
private def S3_FR1_dk : List ℤ := [18298132547771675181056, 31611108086637056229376, 24359002466827452284928, 799474553393774592, 173924546720563200]
private def S3_FR1_M0 : List ℤ := [69803450286134872, -25097271739514688, -19974457019968304, 9303724674253168, 9565722675428740]
private def S3_FR1_M1 : List ℤ := [-25097271739514688, 129612153468519216, 116474073110277568, -50098617126862904, -108349224112728128]
private def S3_FR1_M2 : List ℤ := [-19974457019968304, 116474073110277568, 197695293952966656, 118978133474922032, 6783032630481573]
private def S3_FR1_M3 : List ℤ := [9303724674253168, -50098617126862904, 118978133474922032, 308870642640131648, 226586597782571008]
private def S3_FR1_M4 : List ℤ := [9565722675428740, -108349224112728128, 6783032630481573, 226586597782571008, 210340203589562848]
private def S3_FR1_B0 : List ℤ := [262144]
private def S3_FR1_B1 : List ℤ := [-94254, 262144]
private def S3_FR1_B2 : List ℤ := [-75015, 237591, 262144]
private def S3_FR1_B3 : List ℤ := [34941, -101637, 462704, 262144]
private def S3_FR1_B4 : List ℤ := [35925, -228064, 295100, 190738, 262144]
private def S3_FR1_Ms : List (List ℤ) := [S3_FR1_M0, S3_FR1_M1, S3_FR1_M2, S3_FR1_M3, S3_FR1_M4]
private def S3_FR1_Bs : List (List ℤ) := [S3_FR1_B0, S3_FR1_B1, S3_FR1_B2, S3_FR1_B3, S3_FR1_B4]
private def S3_FR1_MList : List Mon4 := matToM S3_FR1_Ms

private theorem S3_FR1_meta_ok :
    (decide (0 < S3_FR1_den) && decide (0 < S3_FR1_W) &&
      (S3_FR1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FR1_Ms.length = 5) && decide (S3_FR1_Bs.length = 5) &&
      sqMatOK 5 S3_FR1_Ms && symMat 5 S3_FR1_Ms &&
      rowBatchOK S3_FR1_W S3_FR1_Bs S3_FR1_dk 0 S3_FR1_Ms S3_FR1_Bs) = true := by decide +kernel

private lemma S3_FR1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S3_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR1_den : ℝ) * w a * w b :=
  fBlock_psd S3_FR1_meta_ok w

noncomputable def S3_FR1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S3_FR1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FR1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FR1_sym (a b : ℝ) :
    S3_FR1_val a b = S3_FR1_val b a := by
  have hm := S3_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FR1_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S3_FR1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S3_FR1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FR1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FR1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FR1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FR1_evalM (u v t : ℝ) :
    (S3_FR1_sc : ℝ) * evalM u v t S3_FR1_MList =
      (S3_Cbase : ℝ) * S3_FR1_val u v := by
  have hm := S3_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FR1_MList]
  rw [evalM_matToM u v t S3_FR1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FR1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FR1_sc : ℝ) * (S3_FR1_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FR1_sc S3_FR1_den S3_Cbase; norm_num
  dsimp [S3_FR1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FR1_sc : ℝ) * ((((S3_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FR1_sc : ℝ) * (S3_FR1_den : ℝ) *
          ((((S3_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FR2_den : ℤ := 9223372036854775808
private def S3_FR2_W : ℤ := 4398046511104
private def S3_FR2_sc : ℤ := 75075000
private def S3_FR2_dk : List ℤ := [2434390432091511717888, 24723728282124288, 38737293899857920, 54951175220887552]
private def S3_FR2_M0 : List ℤ := [148589856756636224, -26880763276161220, -55863124244928944, 60010593922240968]
private def S3_FR2_M1 : List ℤ := [-26880763276161220, 4871062010869139, 10106429517961534, -10856961828349868]
private def S3_FR2_M2 : List ℤ := [-55863124244928944, 10106429517961534, 21011763976543712, -22561268321982688]
private def S3_FR2_M3 : List ℤ := [60010593922240968, -10856961828349868, -22561268321982688, 24247648758527204]
private def S3_FR2_B0 : List ℤ := [16384]
private def S3_FR2_B1 : List ℤ := [-2964, 16384]
private def S3_FR2_B2 : List ℤ := [-6160, 310, 16384]
private def S3_FR2_B3 : List ℤ := [6617, -2465, 6993, 16384]
private def S3_FR2_Ms : List (List ℤ) := [S3_FR2_M0, S3_FR2_M1, S3_FR2_M2, S3_FR2_M3]
private def S3_FR2_Bs : List (List ℤ) := [S3_FR2_B0, S3_FR2_B1, S3_FR2_B2, S3_FR2_B3]
private def S3_FR2_MList : List Mon4 := matToM S3_FR2_Ms

private theorem S3_FR2_meta_ok :
    (decide (0 < S3_FR2_den) && decide (0 < S3_FR2_W) &&
      (S3_FR2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FR2_Ms.length = 4) && decide (S3_FR2_Bs.length = 4) &&
      sqMatOK 4 S3_FR2_Ms && symMat 4 S3_FR2_Ms &&
      rowBatchOK S3_FR2_W S3_FR2_Bs S3_FR2_dk 0 S3_FR2_Ms S3_FR2_Bs) = true := by decide +kernel

private lemma S3_FR2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S3_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR2_den : ℝ) * w a * w b :=
  fBlock_psd S3_FR2_meta_ok w

noncomputable def S3_FR2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S3_FR2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FR2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FR2_sym (a b : ℝ) :
    S3_FR2_val a b = S3_FR2_val b a := by
  have hm := S3_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FR2_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S3_FR2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S3_FR2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FR2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FR2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FR2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FR2_evalM (u v t : ℝ) :
    (S3_FR2_sc : ℝ) * evalM u v t S3_FR2_MList =
      (S3_Cbase : ℝ) * S3_FR2_val u v := by
  have hm := S3_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FR2_MList]
  rw [evalM_matToM u v t S3_FR2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FR2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FR2_sc : ℝ) * (S3_FR2_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FR2_sc S3_FR2_den S3_Cbase; norm_num
  dsimp [S3_FR2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FR2_sc : ℝ) * ((((S3_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FR2_sc : ℝ) * (S3_FR2_den : ℝ) *
          ((((S3_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FR3_den : ℤ := 18446744073709551616
private def S3_FR3_W : ℤ := 4398046511104
private def S3_FR3_sc : ℤ := 37537500
private def S3_FR3_dk : List ℤ := [737168178870321545216, 62693134060383477760, 2725984585055731712]
private def S3_FR3_M0 : List ℤ := [45006087700729624, -13004208078028130, 71719528865316680]
private def S3_FR3_M1 : List ℤ := [-13004208078028130, 7597955286608777, 4625194466839851]
private def S3_FR3_M2 : List ℤ := [71719528865316680, 4625194466839851, 282494813437124896]
private def S3_FR3_B0 : List ℤ := [16384]
private def S3_FR3_B1 : List ℤ := [-4735, 16384]
private def S3_FR3_B2 : List ℤ := [26116, 108559, 16384]
private def S3_FR3_Ms : List (List ℤ) := [S3_FR3_M0, S3_FR3_M1, S3_FR3_M2]
private def S3_FR3_Bs : List (List ℤ) := [S3_FR3_B0, S3_FR3_B1, S3_FR3_B2]
private def S3_FR3_MList : List Mon4 := matToM S3_FR3_Ms

private theorem S3_FR3_meta_ok :
    (decide (0 < S3_FR3_den) && decide (0 < S3_FR3_W) &&
      (S3_FR3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FR3_Ms.length = 3) && decide (S3_FR3_Bs.length = 3) &&
      sqMatOK 3 S3_FR3_Ms && symMat 3 S3_FR3_Ms &&
      rowBatchOK S3_FR3_W S3_FR3_Bs S3_FR3_dk 0 S3_FR3_Ms S3_FR3_Bs) = true := by decide +kernel

private lemma S3_FR3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S3_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR3_den : ℝ) * w a * w b :=
  fBlock_psd S3_FR3_meta_ok w

noncomputable def S3_FR3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S3_FR3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FR3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FR3_sym (a b : ℝ) :
    S3_FR3_val a b = S3_FR3_val b a := by
  have hm := S3_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FR3_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S3_FR3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S3_FR3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FR3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FR3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FR3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FR3_evalM (u v t : ℝ) :
    (S3_FR3_sc : ℝ) * evalM u v t S3_FR3_MList =
      (S3_Cbase : ℝ) * S3_FR3_val u v := by
  have hm := S3_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FR3_MList]
  rw [evalM_matToM u v t S3_FR3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FR3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FR3_sc : ℝ) * (S3_FR3_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FR3_sc S3_FR3_den S3_Cbase; norm_num
  dsimp [S3_FR3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FR3_sc : ℝ) * ((((S3_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FR3_sc : ℝ) * (S3_FR3_den : ℝ) *
          ((((S3_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FR4_den : ℤ := 18446744073709551616
private def S3_FR4_W : ℤ := 4398046511104
private def S3_FR4_sc : ℤ := 37537500
private def S3_FR4_dk : List ℤ := [47601854094251040, 47701238468274880]
private def S3_FR4_M0 : List ℤ := [15818107454029, -737715643]
private def S3_FR4_M1 : List ℤ := [-737715643, 15824173582142]
private def S3_FR4_B0 : List ℤ := [16384]
private def S3_FR4_B1 : List ℤ := [-4, 16384]
private def S3_FR4_Ms : List (List ℤ) := [S3_FR4_M0, S3_FR4_M1]
private def S3_FR4_Bs : List (List ℤ) := [S3_FR4_B0, S3_FR4_B1]
private def S3_FR4_MList : List Mon4 := matToM S3_FR4_Ms

private theorem S3_FR4_meta_ok :
    (decide (0 < S3_FR4_den) && decide (0 < S3_FR4_W) &&
      (S3_FR4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FR4_Ms.length = 2) && decide (S3_FR4_Bs.length = 2) &&
      sqMatOK 2 S3_FR4_Ms && symMat 2 S3_FR4_Ms &&
      rowBatchOK S3_FR4_W S3_FR4_Bs S3_FR4_dk 0 S3_FR4_Ms S3_FR4_Bs) = true := by decide +kernel

private lemma S3_FR4_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S3_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR4_den : ℝ) * w a * w b :=
  fBlock_psd S3_FR4_meta_ok w

noncomputable def S3_FR4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S3_FR4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FR4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FR4_sym (a b : ℝ) :
    S3_FR4_val a b = S3_FR4_val b a := by
  have hm := S3_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FR4_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S3_FR4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S3_FR4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FR4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FR4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FR4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FR4_evalM (u v t : ℝ) :
    (S3_FR4_sc : ℝ) * evalM u v t S3_FR4_MList =
      (S3_Cbase : ℝ) * S3_FR4_val u v := by
  have hm := S3_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FR4_MList]
  rw [evalM_matToM u v t S3_FR4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FR4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FR4_sc : ℝ) * (S3_FR4_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FR4_sc S3_FR4_den S3_Cbase; norm_num
  dsimp [S3_FR4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FR4_sc : ℝ) * ((((S3_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FR4_sc : ℝ) * (S3_FR4_den : ℝ) *
          ((((S3_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_FR5_den : ℤ := 18446744073709551616
private def S3_FR5_W : ℤ := 4398046511104
private def S3_FR5_sc : ℤ := 37537500
private def S3_FR5_dk : List ℤ := [47600314141152288]
private def S3_FR5_M0 : List ℤ := [15818013462751]
private def S3_FR5_B0 : List ℤ := [16384]
private def S3_FR5_Ms : List (List ℤ) := [S3_FR5_M0]
private def S3_FR5_Bs : List (List ℤ) := [S3_FR5_B0]
private def S3_FR5_MList : List Mon4 := matToM S3_FR5_Ms

private theorem S3_FR5_meta_ok :
    (decide (0 < S3_FR5_den) && decide (0 < S3_FR5_W) &&
      (S3_FR5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S3_FR5_Ms.length = 1) && decide (S3_FR5_Bs.length = 1) &&
      sqMatOK 1 S3_FR5_Ms && symMat 1 S3_FR5_Ms &&
      rowBatchOK S3_FR5_W S3_FR5_Bs S3_FR5_dk 0 S3_FR5_Ms S3_FR5_Bs) = true := by decide +kernel

private lemma S3_FR5_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S3_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR5_den : ℝ) * w a * w b :=
  fBlock_psd S3_FR5_meta_ok w

noncomputable def S3_FR5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S3_FR5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S3_FR5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S3_FR5_sym (a b : ℝ) :
    S3_FR5_val a b = S3_FR5_val b a := by
  have hm := S3_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S3_FR5_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S3_FR5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S3_FR5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S3_FR5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S3_FR5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S3_FR5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S3_FR5_evalM (u v t : ℝ) :
    (S3_FR5_sc : ℝ) * evalM u v t S3_FR5_MList =
      (S3_Cbase : ℝ) * S3_FR5_val u v := by
  have hm := S3_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S3_FR5_MList]
  rw [evalM_matToM u v t S3_FR5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S3_FR5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S3_FR5_sc : ℝ) * (S3_FR5_den : ℝ) = (S3_Cbase : ℝ) := by
    unfold S3_FR5_sc S3_FR5_den S3_Cbase; norm_num
  dsimp [S3_FR5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S3_FR5_sc : ℝ) * ((((S3_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S3_FR5_sc : ℝ) * (S3_FR5_den : ℝ) *
          ((((S3_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S3_FR5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S3_P_base_0 : List Mon4 := [⟨0, 0, 0, -15023630420786433571125000⟩, ⟨0, 0, 1, 39003525021036452764387500⟩, ⟨0, 0, 2, 38274309206734593993000000⟩, ⟨0, 0, 3, 19790019685944373115250000⟩, ⟨0, 0, 4, 4750219015869327000000⟩, ⟨0, 0, 5, 9500319526828330200000⟩, ⟨0, 1, 0, 2945427554338923053400000⟩, ⟨0, 1, 1, -4749872910885968365500000⟩, ⟨0, 1, 2, -7072913335130990146800000⟩, ⟨0, 1, 3, -8258113074248148711600000⟩, ⟨0, 1, 4, -330147374356800000⟩, ⟨0, 2, 0, 33065368605401936253450000⟩]
private def S3_P_base_1 : List Mon4 := [⟨0, 2, 1, -9984409259594163569175000⟩, ⟨0, 2, 2, -15269222567499815514600000⟩, ⟨0, 2, 3, 5592752201926228889550000⟩, ⟨0, 3, 0, -16346757272762264548200000⟩, ⟨0, 3, 1, -3696120826402568163600000⟩, ⟨0, 3, 2, 12757855531244078455200000⟩, ⟨0, 4, 0, -26512227948855334610925000⟩, ⟨0, 4, 1, 8392513026284274174787500⟩, ⟨0, 5, 0, -28073383523207837014200000⟩, ⟨1, 0, 0, 2945427554338923053400000⟩, ⟨1, 0, 1, -4749872910885968365500000⟩, ⟨1, 0, 2, -7072913335130990146800000⟩]
private def S3_P_base_2 : List Mon4 := [⟨1, 0, 3, -8258113074248148711600000⟩, ⟨1, 0, 4, -330147374356800000⟩, ⟨1, 1, 0, 12833856556037029462950000⟩, ⟨1, 1, 1, -24060424955852843307750000⟩, ⟨1, 1, 2, -58066690949551172438550000⟩, ⟨1, 1, 3, 4973331691798027357800000⟩, ⟨1, 1, 4, -42749481632771413500000⟩, ⟨1, 2, 0, -12938122866743209235100000⟩, ⟨1, 2, 1, 7233454666982663519400000⟩, ⟨1, 2, 2, 27596519619587305186800000⟩, ⟨1, 2, 3, 9114167541336359502000000⟩, ⟨1, 3, 0, -7721626507645132732650000⟩]
private def S3_P_base_3 : List Mon4 := [⟨1, 3, 1, -47635958433030814897050000⟩, ⟨1, 3, 2, -19131082100392411299150000⟩, ⟨1, 4, 0, 21424461159288482295000000⟩, ⟨1, 4, 1, -106635146493014592152700000⟩, ⟨1, 5, 0, 9275774704742604158100000⟩, ⟨2, 0, 0, 33065368605401936253450000⟩, ⟨2, 0, 1, -9984409259594163569175000⟩, ⟨2, 0, 2, -15269222567499815514600000⟩, ⟨2, 0, 3, 5592752201926228889550000⟩, ⟨2, 1, 0, -12938122866743209235100000⟩, ⟨2, 1, 1, 7233454666982663519400000⟩, ⟨2, 1, 2, 27596519619587305186800000⟩]
private def S3_P_base_4 : List Mon4 := [⟨2, 1, 3, 9114167541336359502000000⟩, ⟨2, 2, 0, -39383694064669508503950000⟩, ⟨2, 2, 1, 47206176150327760265700000⟩, ⟨2, 2, 2, -8856247252708990134000000⟩, ⟨2, 2, 3, 86341747462403930747250000⟩, ⟨2, 3, 0, 8500474685738058223200000⟩, ⟨2, 3, 1, 120343780241340095239800000⟩, ⟨2, 3, 2, -32431379821791911360400000⟩, ⟨2, 4, 0, 41661185380396542460500000⟩, ⟨2, 4, 1, 184482265377135342291675000⟩, ⟨2, 5, 0, 29147875547018148620700000⟩, ⟨3, 0, 0, -16346757272762264548200000⟩]
private def S3_P_base_5 : List Mon4 := [⟨3, 0, 1, -3696120826402568163600000⟩, ⟨3, 0, 2, 12757855531244078455200000⟩, ⟨3, 1, 0, -7721626507645132732650000⟩, ⟨3, 1, 1, -47635958433030814897050000⟩, ⟨3, 1, 2, -19131082100392411299150000⟩, ⟨3, 2, 0, 8500474685738058223200000⟩, ⟨3, 2, 1, 120343780241340095239800000⟩, ⟨3, 2, 2, -32431379821791911360400000⟩, ⟨3, 3, 0, 3975204535566406041900000⟩, ⟨3, 3, 1, 495621797356219653769650000⟩, ⟨3, 3, 2, -254611855005455209312050000⟩, ⟨3, 4, 0, -119446710464335999344600000⟩]
private def S3_P_base_6 : List Mon4 := [⟨3, 4, 1, 445137565630904734087500000⟩, ⟨3, 5, 0, -119214226812311811330150000⟩, ⟨4, 0, 0, -26512227948855334610925000⟩, ⟨4, 0, 1, 8392513026284274174787500⟩, ⟨4, 1, 0, 21424461159288482295000000⟩, ⟨4, 1, 1, -106635146493014592152700000⟩, ⟨4, 2, 0, 41661185380396542460500000⟩, ⟨4, 2, 1, 184482265377135342291675000⟩, ⟨4, 3, 0, -119446710464335999344600000⟩, ⟨4, 3, 1, 445137565630904734087500000⟩, ⟨4, 4, 0, -404667294549862945575975000⟩, ⟨4, 4, 1, 540640872754669904254537500⟩]
private def S3_P_base_7 : List Mon4 := [⟨4, 5, 0, -257620554708362325179700000⟩, ⟨5, 0, 0, -28073383523207837014200000⟩, ⟨5, 1, 0, 9275774704742604158100000⟩, ⟨5, 2, 0, 29147875547018148620700000⟩, ⟨5, 3, 0, -119214226812311811330150000⟩, ⟨5, 4, 0, -257620554708362325179700000⟩, ⟨5, 5, 0, -82308473492932948511250000⟩]
def S3_P_base_qs : List (List Mon4) := [S3_P_base_0, S3_P_base_1, S3_P_base_2, S3_P_base_3, S3_P_base_4, S3_P_base_5, S3_P_base_6, S3_P_base_7]
private def S3_R_base_0 : List Mon4 := [⟨0, 0, 0, -10641753007529869287562500⟩, ⟨0, 0, 1, 15896696913129677357212500⟩, ⟨0, 0, 2, 22306016814340484124900000⟩, ⟨0, 0, 3, 6745788694657392730350000⟩, ⟨0, 0, 4, 4750177668444908700000⟩, ⟨0, 0, 5, 9500298885728250600000⟩, ⟨0, 1, 0, 4263549437379619074187500⟩, ⟨0, 1, 1, -6072274321189318016775000⟩, ⟨0, 1, 2, -4036146384379599590100000⟩, ⟨0, 1, 3, -1952581842915923719500000⟩, ⟨0, 1, 4, -221536007592900000⟩, ⟨0, 2, 0, 18551324639749421144625000⟩]
private def S3_R_base_1 : List Mon4 := [⟨0, 2, 1, -9012534523047121691625000⟩, ⟨0, 2, 2, -8383097927707636032900000⟩, ⟨0, 2, 3, 10780562632734459815250000⟩, ⟨0, 3, 0, -6057385765665770711175000⟩, ⟨0, 3, 1, 1329472137491283560775000⟩, ⟨0, 3, 2, 9010590455888473752300000⟩, ⟨0, 4, 0, -9421781450435941699612500⟩, ⟨0, 4, 1, 10952070807178515326812500⟩, ⟨0, 5, 0, -873388181208220890712500⟩, ⟨1, 0, 0, 4263549437379619074187500⟩, ⟨1, 0, 1, -6072274321189318016775000⟩, ⟨1, 0, 2, -4036146384379599590100000⟩]
private def S3_R_base_2 : List Mon4 := [⟨1, 0, 3, -1952581842915923719500000⟩, ⟨1, 0, 4, -221536007592900000⟩, ⟨1, 1, 0, 4960907816635590206887500⟩, ⟨1, 1, 1, -6545128681797878584912500⟩, ⟨1, 1, 2, -19510728122366894212800000⟩, ⟨1, 1, 3, 1121832275610528231750000⟩, ⟨1, 1, 4, -42749495101924010400000⟩, ⟨1, 2, 0, 2594748002518940718450000⟩, ⟨1, 2, 1, 41064165829691607340237500⟩, ⟨1, 2, 2, 7375225699333687895700000⟩, ⟨1, 2, 3, 694473835340033999250000⟩, ⟨1, 3, 0, 20198402081294376439500000⟩]
private def S3_R_base_3 : List Mon4 := [⟨1, 3, 1, 2577205871931572894512500⟩, ⟨1, 3, 2, -33967108717403394883350000⟩, ⟨1, 4, 0, -7546404607585724418037500⟩, ⟨1, 4, 1, -50037598200932201622262500⟩, ⟨1, 5, 0, -19394349521540248542787500⟩, ⟨2, 0, 0, 18551324639749421144625000⟩, ⟨2, 0, 1, -9012534523047121691625000⟩, ⟨2, 0, 2, -8383097927707636032900000⟩, ⟨2, 0, 3, 10780562632734459815250000⟩, ⟨2, 1, 0, 2594748002518940718450000⟩, ⟨2, 1, 1, 41064165829691607340237500⟩, ⟨2, 1, 2, 7375225699333687895700000⟩]
private def S3_R_base_4 : List Mon4 := [⟨2, 1, 3, 694473835340033999250000⟩, ⟨2, 2, 0, 2226305333494130551162500⟩, ⟨2, 2, 1, 57436197967748964464100000⟩, ⟨2, 2, 2, -243831709432660699350000⟩, ⟨2, 2, 3, 42480715855527556356750000⟩, ⟨2, 3, 0, -35450562966517419858637500⟩, ⟨2, 3, 1, 28821718706683427087062500⟩, ⟨2, 3, 2, -5470994393813749450650000⟩, ⟨2, 4, 0, -41739638230545026058787500⟩, ⟨2, 4, 1, 61359468282576199260525000⟩, ⟨2, 5, 0, -19435424871023288239612500⟩, ⟨3, 0, 0, -6057385765665770711175000⟩]
private def S3_R_base_5 : List Mon4 := [⟨3, 0, 1, 1329472137491283560775000⟩, ⟨3, 0, 2, 9010590455888473752300000⟩, ⟨3, 1, 0, 20198402081294376439500000⟩, ⟨3, 1, 1, 2577205871931572894512500⟩, ⟨3, 1, 2, -33967108717403394883350000⟩, ⟨3, 2, 0, -35450562966517419858637500⟩, ⟨3, 2, 1, 28821718706683427087062500⟩, ⟨3, 2, 2, -5470994393813749450650000⟩, ⟨3, 3, 0, -42488167346401008106875000⟩, ⟨3, 3, 1, 89001395126478260063137500⟩, ⟨3, 3, 2, -123644621123062265075850000⟩, ⟨3, 4, 0, -30301814267586583909687500⟩]
private def S3_R_base_6 : List Mon4 := [⟨3, 4, 1, 76381668769960498256812500⟩, ⟨3, 5, 0, -29275854327299224519875000⟩, ⟨4, 0, 0, -9421781450435941699612500⟩, ⟨4, 0, 1, 10952070807178515326812500⟩, ⟨4, 1, 0, -7546404607585724418037500⟩, ⟨4, 1, 1, -50037598200932201622262500⟩, ⟨4, 2, 0, -41739638230545026058787500⟩, ⟨4, 2, 1, 61359468282576199260525000⟩, ⟨4, 3, 0, -30301814267586583909687500⟩, ⟨4, 3, 1, 76381668769960498256812500⟩, ⟨4, 4, 0, -15803708702695553489850000⟩, ⟨4, 4, 1, 151326275968680201851962500⟩]
private def S3_R_base_7 : List Mon4 := [⟨4, 5, 0, 7287403222238771807175000⟩, ⟨5, 0, 0, -873388181208220890712500⟩, ⟨5, 1, 0, -19394349521540248542787500⟩, ⟨5, 2, 0, -19435424871023288239612500⟩, ⟨5, 3, 0, -29275854327299224519875000⟩, ⟨5, 4, 0, 7287403222238771807175000⟩, ⟨5, 5, 0, 6836647781950431507562500⟩]
def S3_R_base_qs : List (List Mon4) := [S3_R_base_0, S3_R_base_1, S3_R_base_2, S3_R_base_3, S3_R_base_4, S3_R_base_5, S3_R_base_6, S3_R_base_7]

noncomputable def S3_P_fn (a b c : ℝ) : ℝ := S3_FP0_val a b * projectedPower a b c 0 + S3_FP1_val a b * projectedPower a b c 1 + S3_FP2_val a b * projectedPower a b c 2 + S3_FP3_val a b * projectedPower a b c 3 + S3_FP4_val a b * projectedPower a b c 4 + S3_FP5_val a b * projectedPower a b c 5

lemma S3_P_sym (a b c : ℝ) : S3_P_fn a b c = S3_P_fn b a c := by
  dsimp [S3_P_fn]
  rw [S3_FP0_sym a b, projectedPower_swapUV_0 a b c, S3_FP1_sym a b, projectedPower_swapUV_1 a b c, S3_FP2_sym a b, projectedPower_swapUV_2 a b c, S3_FP3_sym a b, projectedPower_swapUV_3 a b c, S3_FP4_sym a b, projectedPower_swapUV_4 a b c, S3_FP5_sym a b, projectedPower_swapUV_5 a b c]

lemma S3_P_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S3_P_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S3_P_fn, S3_FP0_val, S3_FP1_val, S3_FP2_val, S3_FP3_val, S3_FP4_val, S3_FP5_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S3_FP0_psd (n := 6) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S3_FP1_psd (n := 5) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S3_FP2_psd (n := 4) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S3_FP3_psd (n := 3) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S3_FP4_psd (n := 2) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S3_FP5_psd (n := 1) (k := 5)
  linarith only [h0, h1, h2, h3, h4, h5]

private def S3_P_raw_qs : List (List Mon4) := mulTermsByM S3_FP0_MList (scaleM S3_FP0_sc q0_r) ++ mulTermsByM S3_FP1_MList (scaleM S3_FP1_sc q1_r) ++ mulTermsByM S3_FP2_MList (scaleM S3_FP2_sc q2_r) ++ mulTermsByM S3_FP3_MList (scaleM S3_FP3_sc q3_r) ++ mulTermsByM S3_FP4_MList (scaleM S3_FP4_sc q4_r) ++ mulTermsByM S3_FP5_MList (scaleM S3_FP5_sc q5_r)

private theorem S3_P_raw_bounds :
    (S3_P_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S3_P_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S3_P_raw_qs.length ≤ 1024 ∧ S3_P_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S3_P_raw_qs) (toSTreeM S3_P_base_qs) = true := by decide +kernel

lemma S3_P_base_eq (u v t : ℝ) :
    evalMM u v t S3_P_base_qs = (S3_Cbase : ℝ) * S3_P_fn u v t := by
  have hb := S3_P_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S3_FP0_MList (scaleM S3_FP0_sc q0_r)) =
      (S3_Cbase : ℝ) * (S3_FP0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S3_FP0_evalM u v t
    calc ((S3_FP0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S3_FP0_MList
        = projectedPower u v t 0 * ((S3_FP0_sc : ℝ) * evalM u v t S3_FP0_MList) := by ring
      _ = projectedPower u v t 0 * ((S3_Cbase : ℝ) * S3_FP0_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FP0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S3_FP1_MList (scaleM S3_FP1_sc q1_r)) =
      (S3_Cbase : ℝ) * (S3_FP1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S3_FP1_evalM u v t
    calc ((S3_FP1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S3_FP1_MList
        = projectedPower u v t 1 * ((S3_FP1_sc : ℝ) * evalM u v t S3_FP1_MList) := by ring
      _ = projectedPower u v t 1 * ((S3_Cbase : ℝ) * S3_FP1_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FP1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S3_FP2_MList (scaleM S3_FP2_sc q2_r)) =
      (S3_Cbase : ℝ) * (S3_FP2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S3_FP2_evalM u v t
    calc ((S3_FP2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S3_FP2_MList
        = projectedPower u v t 2 * ((S3_FP2_sc : ℝ) * evalM u v t S3_FP2_MList) := by ring
      _ = projectedPower u v t 2 * ((S3_Cbase : ℝ) * S3_FP2_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FP2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S3_FP3_MList (scaleM S3_FP3_sc q3_r)) =
      (S3_Cbase : ℝ) * (S3_FP3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S3_FP3_evalM u v t
    calc ((S3_FP3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S3_FP3_MList
        = projectedPower u v t 3 * ((S3_FP3_sc : ℝ) * evalM u v t S3_FP3_MList) := by ring
      _ = projectedPower u v t 3 * ((S3_Cbase : ℝ) * S3_FP3_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FP3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S3_FP4_MList (scaleM S3_FP4_sc q4_r)) =
      (S3_Cbase : ℝ) * (S3_FP4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S3_FP4_evalM u v t
    calc ((S3_FP4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S3_FP4_MList
        = projectedPower u v t 4 * ((S3_FP4_sc : ℝ) * evalM u v t S3_FP4_MList) := by ring
      _ = projectedPower u v t 4 * ((S3_Cbase : ℝ) * S3_FP4_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FP4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S3_FP5_MList (scaleM S3_FP5_sc q5_r)) =
      (S3_Cbase : ℝ) * (S3_FP5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S3_FP5_evalM u v t
    calc ((S3_FP5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S3_FP5_MList
        = projectedPower u v t 5 * ((S3_FP5_sc : ℝ) * evalM u v t S3_FP5_MList) := by ring
      _ = projectedPower u v t 5 * ((S3_Cbase : ℝ) * S3_FP5_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FP5_val u v * projectedPower u v t 5) := by ring
  dsimp [S3_P_raw_qs, S3_P_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5]


noncomputable def S3_R_fn (a b c : ℝ) : ℝ := S3_FR0_val a b * projectedPower a b c 0 + S3_FR1_val a b * projectedPower a b c 1 + S3_FR2_val a b * projectedPower a b c 2 + S3_FR3_val a b * projectedPower a b c 3 + S3_FR4_val a b * projectedPower a b c 4 + S3_FR5_val a b * projectedPower a b c 5

lemma S3_R_sym (a b c : ℝ) : S3_R_fn a b c = S3_R_fn b a c := by
  dsimp [S3_R_fn]
  rw [S3_FR0_sym a b, projectedPower_swapUV_0 a b c, S3_FR1_sym a b, projectedPower_swapUV_1 a b c, S3_FR2_sym a b, projectedPower_swapUV_2 a b c, S3_FR3_sym a b, projectedPower_swapUV_3 a b c, S3_FR4_sym a b, projectedPower_swapUV_4 a b c, S3_FR5_sym a b, projectedPower_swapUV_5 a b c]

lemma S3_R_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S3_R_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S3_R_fn, S3_FR0_val, S3_FR1_val, S3_FR2_val, S3_FR3_val, S3_FR4_val, S3_FR5_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S3_FR0_psd (n := 6) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S3_FR1_psd (n := 5) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S3_FR2_psd (n := 4) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S3_FR3_psd (n := 3) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S3_FR4_psd (n := 2) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S3_FR5_psd (n := 1) (k := 5)
  linarith only [h0, h1, h2, h3, h4, h5]

private def S3_R_raw_qs : List (List Mon4) := mulTermsByM S3_FR0_MList (scaleM S3_FR0_sc q0_r) ++ mulTermsByM S3_FR1_MList (scaleM S3_FR1_sc q1_r) ++ mulTermsByM S3_FR2_MList (scaleM S3_FR2_sc q2_r) ++ mulTermsByM S3_FR3_MList (scaleM S3_FR3_sc q3_r) ++ mulTermsByM S3_FR4_MList (scaleM S3_FR4_sc q4_r) ++ mulTermsByM S3_FR5_MList (scaleM S3_FR5_sc q5_r)

private theorem S3_R_raw_bounds :
    (S3_R_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S3_R_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S3_R_raw_qs.length ≤ 1024 ∧ S3_R_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S3_R_raw_qs) (toSTreeM S3_R_base_qs) = true := by decide +kernel

lemma S3_R_base_eq (u v t : ℝ) :
    evalMM u v t S3_R_base_qs = (S3_Cbase : ℝ) * S3_R_fn u v t := by
  have hb := S3_R_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S3_FR0_MList (scaleM S3_FR0_sc q0_r)) =
      (S3_Cbase : ℝ) * (S3_FR0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S3_FR0_evalM u v t
    calc ((S3_FR0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S3_FR0_MList
        = projectedPower u v t 0 * ((S3_FR0_sc : ℝ) * evalM u v t S3_FR0_MList) := by ring
      _ = projectedPower u v t 0 * ((S3_Cbase : ℝ) * S3_FR0_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FR0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S3_FR1_MList (scaleM S3_FR1_sc q1_r)) =
      (S3_Cbase : ℝ) * (S3_FR1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S3_FR1_evalM u v t
    calc ((S3_FR1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S3_FR1_MList
        = projectedPower u v t 1 * ((S3_FR1_sc : ℝ) * evalM u v t S3_FR1_MList) := by ring
      _ = projectedPower u v t 1 * ((S3_Cbase : ℝ) * S3_FR1_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FR1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S3_FR2_MList (scaleM S3_FR2_sc q2_r)) =
      (S3_Cbase : ℝ) * (S3_FR2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S3_FR2_evalM u v t
    calc ((S3_FR2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S3_FR2_MList
        = projectedPower u v t 2 * ((S3_FR2_sc : ℝ) * evalM u v t S3_FR2_MList) := by ring
      _ = projectedPower u v t 2 * ((S3_Cbase : ℝ) * S3_FR2_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FR2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S3_FR3_MList (scaleM S3_FR3_sc q3_r)) =
      (S3_Cbase : ℝ) * (S3_FR3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S3_FR3_evalM u v t
    calc ((S3_FR3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S3_FR3_MList
        = projectedPower u v t 3 * ((S3_FR3_sc : ℝ) * evalM u v t S3_FR3_MList) := by ring
      _ = projectedPower u v t 3 * ((S3_Cbase : ℝ) * S3_FR3_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FR3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S3_FR4_MList (scaleM S3_FR4_sc q4_r)) =
      (S3_Cbase : ℝ) * (S3_FR4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S3_FR4_evalM u v t
    calc ((S3_FR4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S3_FR4_MList
        = projectedPower u v t 4 * ((S3_FR4_sc : ℝ) * evalM u v t S3_FR4_MList) := by ring
      _ = projectedPower u v t 4 * ((S3_Cbase : ℝ) * S3_FR4_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FR4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S3_FR5_MList (scaleM S3_FR5_sc q5_r)) =
      (S3_Cbase : ℝ) * (S3_FR5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S3_FR5_evalM u v t
    calc ((S3_FR5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S3_FR5_MList
        = projectedPower u v t 5 * ((S3_FR5_sc : ℝ) * evalM u v t S3_FR5_MList) := by ring
      _ = projectedPower u v t 5 * ((S3_Cbase : ℝ) * S3_FR5_val u v) := by rw [hm]
      _ = (S3_Cbase : ℝ) * (S3_FR5_val u v * projectedPower u v t 5) := by ring
  dsimp [S3_R_raw_qs, S3_R_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5]

end Sphere.Work.M604
