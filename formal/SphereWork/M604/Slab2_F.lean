import SphereWork.M604.QPolys
import SphereWork.M604.Helpers

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S2_Ctot : ℤ := 41546679340012337627136000000
def S2_Cbase : ℤ := 692444655666872293785600000
lemma S2_Ctot_pos : (0 : ℝ) < (S2_Ctot : ℝ) := by unfold S2_Ctot; norm_num
lemma S2_Cbase_pos : (0 : ℝ) < (S2_Cbase : ℝ) := by unfold S2_Cbase; norm_num
lemma S2_Ctot_eq : (S2_Ctot : ℝ) = 60 * (S2_Cbase : ℝ) := by
  unfold S2_Ctot S2_Cbase; norm_num

private def S2_FP0_den : ℤ := 4611686018427387904
private def S2_FP0_W : ℤ := 18014398509481984
private def S2_FP0_sc : ℤ := 150150000
private def S2_FP0_dk : List ℤ := [5560425561268548534272, 85332090173567302369280, 2468173388191891456, 8970213700824727552, 1561149932906217472, 2587899174590611456]
private def S2_FP0_M0 : List ℤ := [21214568364495388, -5176826964890613, 39258763707174552, -49236368965801848, -106634138998838480, -186513212207591392]
private def S2_FP0_M1 : List ℤ := [-5176826964890613, 326782772519883200, -68938443606653664, -231787376620938496, 88077621260150384, 191282338749779936]
private def S2_FP0_M2 : List ℤ := [39258763707174552, -68938443606653664, 83497854893129520, -46672931760367664, -208688543000323264, -371818507308962304]
private def S2_FP0_M3 : List ℤ := [-49236368965801848, -231787376620938496, -46672931760367664, 296930012166373568, 201051071004478688, 323780243413460928]
private def S2_FP0_M4 : List ℤ := [-106634138998838480, 88077621260150384, -208688543000323264, 201051071004478688, 547924597332859968, 965473452307086336]
private def S2_FP0_M5 : List ℤ := [-186513212207591392, 191282338749779936, -371818507308962304, 323780243413460928, 965473452307086336, 1705434164543343360]
private def S2_FP0_B0 : List ℤ := [262144]
private def S2_FP0_B1 : List ℤ := [-63979, 262144]
private def S2_FP0_B2 : List ℤ := [485186, -47801, 262144]
private def S2_FP0_B3 : List ℤ := [-608496, -196340, -37836, 262144]
private def S2_FP0_B4 : List ℤ := [-1317856, 49972, -302504, 24616, 262144]
private def S2_FP0_B5 : List ℤ := [-2305056, 117385, -929225, 61291, 189406, 262144]
private def S2_FP0_Ms : List (List ℤ) := [S2_FP0_M0, S2_FP0_M1, S2_FP0_M2, S2_FP0_M3, S2_FP0_M4, S2_FP0_M5]
private def S2_FP0_Bs : List (List ℤ) := [S2_FP0_B0, S2_FP0_B1, S2_FP0_B2, S2_FP0_B3, S2_FP0_B4, S2_FP0_B5]
private def S2_FP0_MList : List Mon4 := matToM S2_FP0_Ms

private theorem S2_FP0_meta_ok :
    (decide (0 < S2_FP0_den) && decide (0 < S2_FP0_W) &&
      (S2_FP0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FP0_Ms.length = 6) && decide (S2_FP0_Bs.length = 6) &&
      sqMatOK 6 S2_FP0_Ms && symMat 6 S2_FP0_Ms &&
      rowBatchOK S2_FP0_W S2_FP0_Bs S2_FP0_dk 0 S2_FP0_Ms S2_FP0_Bs) = true := by decide +kernel

private lemma S2_FP0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S2_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP0_den : ℝ) * w a * w b :=
  fBlock_psd S2_FP0_meta_ok w

noncomputable def S2_FP0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S2_FP0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FP0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FP0_sym (a b : ℝ) :
    S2_FP0_val a b = S2_FP0_val b a := by
  have hm := S2_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FP0_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S2_FP0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S2_FP0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FP0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FP0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FP0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FP0_evalM (u v t : ℝ) :
    (S2_FP0_sc : ℝ) * evalM u v t S2_FP0_MList =
      (S2_Cbase : ℝ) * S2_FP0_val u v := by
  have hm := S2_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FP0_MList]
  rw [evalM_matToM u v t S2_FP0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FP0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FP0_sc : ℝ) * (S2_FP0_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FP0_sc S2_FP0_den S2_Cbase; norm_num
  dsimp [S2_FP0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FP0_sc : ℝ) * ((((S2_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FP0_sc : ℝ) * (S2_FP0_den : ℝ) *
          ((((S2_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FP1_den : ℤ := 2305843009213693952
private def S2_FP1_W : ℤ := 18014398509481984
private def S2_FP1_sc : ℤ := 300300000
private def S2_FP1_dk : List ℤ := [44644083459175198228480, 51610157096661579464704, 52935204506452973584384, 977252575390728192, 146874406197526528]
private def S2_FP1_M0 : List ℤ := [170305277188156384, -31763794158665724, -83483530539132928, 7550537842407173, 18258530570105276]
private def S2_FP1_M1 : List ℤ := [-31763794158665724, 202803089908029152, 5207308544726080, -298079958859334336, -315979888090849600]
private def S2_FP1_M2 : List ℤ := [-83483530539132928, 5207308544726080, 243402872779917568, 529798413893646720, 401483769372749120]
private def S2_FP1_M3 : List ℤ := [7550537842407173, -298079958859334336, 529798413893646720, 1775577173377734400, 1482246984010315776]
private def S2_FP1_M4 : List ℤ := [18258530570105276, -315979888090849600, 401483769372749120, 1482246984010315776, 1266903570103211776]
private def S2_FP1_B0 : List ℤ := [262144]
private def S2_FP1_B1 : List ℤ := [-48893, 262144]
private def S2_FP1_B2 : List ℤ := [-128504, -13799, 262144]
private def S2_FP1_B3 : List ℤ := [11622, -395022, 672306, 262144]
private def S2_FP1_B4 : List ℤ := [28105, -416196, 511458, 209248, 262144]
private def S2_FP1_Ms : List (List ℤ) := [S2_FP1_M0, S2_FP1_M1, S2_FP1_M2, S2_FP1_M3, S2_FP1_M4]
private def S2_FP1_Bs : List (List ℤ) := [S2_FP1_B0, S2_FP1_B1, S2_FP1_B2, S2_FP1_B3, S2_FP1_B4]
private def S2_FP1_MList : List Mon4 := matToM S2_FP1_Ms

private theorem S2_FP1_meta_ok :
    (decide (0 < S2_FP1_den) && decide (0 < S2_FP1_W) &&
      (S2_FP1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FP1_Ms.length = 5) && decide (S2_FP1_Bs.length = 5) &&
      sqMatOK 5 S2_FP1_Ms && symMat 5 S2_FP1_Ms &&
      rowBatchOK S2_FP1_W S2_FP1_Bs S2_FP1_dk 0 S2_FP1_Ms S2_FP1_Bs) = true := by decide +kernel

private lemma S2_FP1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S2_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP1_den : ℝ) * w a * w b :=
  fBlock_psd S2_FP1_meta_ok w

noncomputable def S2_FP1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S2_FP1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FP1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FP1_sym (a b : ℝ) :
    S2_FP1_val a b = S2_FP1_val b a := by
  have hm := S2_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FP1_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S2_FP1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S2_FP1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FP1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FP1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FP1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FP1_evalM (u v t : ℝ) :
    (S2_FP1_sc : ℝ) * evalM u v t S2_FP1_MList =
      (S2_Cbase : ℝ) * S2_FP1_val u v := by
  have hm := S2_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FP1_MList]
  rw [evalM_matToM u v t S2_FP1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FP1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FP1_sc : ℝ) * (S2_FP1_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FP1_sc S2_FP1_den S2_Cbase; norm_num
  dsimp [S2_FP1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FP1_sc : ℝ) * ((((S2_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FP1_sc : ℝ) * (S2_FP1_den : ℝ) *
          ((((S2_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FP2_den : ℤ := 9223372036854775808
private def S2_FP2_W : ℤ := 18014398509481984
private def S2_FP2_sc : ℤ := 75075000
private def S2_FP2_dk : List ℤ := [74822585116534073458688, 162167686655535480832, 43043494291149160448, 1440012161710555136]
private def S2_FP2_M0 : List ℤ := [285431967211462144, -44307616745229240, -135750782136408448, 52006350490591272]
private def S2_FP2_M1 : List ℤ := [-44307616745229240, 7503105853485193, 13573506670909546, -21352670467641676]
private def S2_FP2_M2 : List ℤ := [-135750782136408448, 13573506670909546, 155652544305801152, 136539330703749488]
private def S2_FP2_M3 : List ℤ := [52006350490591272, -21352670467641676, 136539330703749488, 295047581472685824]
private def S2_FP2_B0 : List ℤ := [262144]
private def S2_FP2_B1 : List ℤ := [-40694, 262144]
private def S2_FP2_B2 : List ℤ := [-124678, -3177985, 262144]
private def S2_FP2_B3 : List ℤ := [47764, -5627280, 455714, 262144]
private def S2_FP2_Ms : List (List ℤ) := [S2_FP2_M0, S2_FP2_M1, S2_FP2_M2, S2_FP2_M3]
private def S2_FP2_Bs : List (List ℤ) := [S2_FP2_B0, S2_FP2_B1, S2_FP2_B2, S2_FP2_B3]
private def S2_FP2_MList : List Mon4 := matToM S2_FP2_Ms

private theorem S2_FP2_meta_ok :
    (decide (0 < S2_FP2_den) && decide (0 < S2_FP2_W) &&
      (S2_FP2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FP2_Ms.length = 4) && decide (S2_FP2_Bs.length = 4) &&
      sqMatOK 4 S2_FP2_Ms && symMat 4 S2_FP2_Ms &&
      rowBatchOK S2_FP2_W S2_FP2_Bs S2_FP2_dk 0 S2_FP2_Ms S2_FP2_Bs) = true := by decide +kernel

private lemma S2_FP2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S2_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP2_den : ℝ) * w a * w b :=
  fBlock_psd S2_FP2_meta_ok w

noncomputable def S2_FP2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S2_FP2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FP2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FP2_sym (a b : ℝ) :
    S2_FP2_val a b = S2_FP2_val b a := by
  have hm := S2_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FP2_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S2_FP2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S2_FP2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FP2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FP2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FP2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FP2_evalM (u v t : ℝ) :
    (S2_FP2_sc : ℝ) * evalM u v t S2_FP2_MList =
      (S2_Cbase : ℝ) * S2_FP2_val u v := by
  have hm := S2_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FP2_MList]
  rw [evalM_matToM u v t S2_FP2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FP2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FP2_sc : ℝ) * (S2_FP2_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FP2_sc S2_FP2_den S2_Cbase; norm_num
  dsimp [S2_FP2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FP2_sc : ℝ) * ((((S2_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FP2_sc : ℝ) * (S2_FP2_den : ℝ) *
          ((((S2_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FP3_den : ℤ := 4611686018427387904
private def S2_FP3_W : ℤ := 4398046511104
private def S2_FP3_sc : ℤ := 150150000
private def S2_FP3_dk : List ℤ := [609225962546182094848, 43406710814031183872, 600402103011115008]
private def S2_FP3_M0 : List ℤ := [37187429995775768, -14537204752242846, 3680685363863569]
private def S2_FP3_M1 : List ℤ := [-14537204752242846, 8335899804435278, 18947797669042352]
private def S2_FP3_M2 : List ℤ := [3680685363863569, 18947797669042352, 157281369017102144]
private def S2_FP3_B0 : List ℤ := [16384]
private def S2_FP3_B1 : List ℤ := [-6405, 16384]
private def S2_FP3_B2 : List ℤ := [1622, 126076, 16384]
private def S2_FP3_Ms : List (List ℤ) := [S2_FP3_M0, S2_FP3_M1, S2_FP3_M2]
private def S2_FP3_Bs : List (List ℤ) := [S2_FP3_B0, S2_FP3_B1, S2_FP3_B2]
private def S2_FP3_MList : List Mon4 := matToM S2_FP3_Ms

private theorem S2_FP3_meta_ok :
    (decide (0 < S2_FP3_den) && decide (0 < S2_FP3_W) &&
      (S2_FP3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FP3_Ms.length = 3) && decide (S2_FP3_Bs.length = 3) &&
      sqMatOK 3 S2_FP3_Ms && symMat 3 S2_FP3_Ms &&
      rowBatchOK S2_FP3_W S2_FP3_Bs S2_FP3_dk 0 S2_FP3_Ms S2_FP3_Bs) = true := by decide +kernel

private lemma S2_FP3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S2_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP3_den : ℝ) * w a * w b :=
  fBlock_psd S2_FP3_meta_ok w

noncomputable def S2_FP3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S2_FP3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FP3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FP3_sym (a b : ℝ) :
    S2_FP3_val a b = S2_FP3_val b a := by
  have hm := S2_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FP3_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S2_FP3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S2_FP3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FP3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FP3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FP3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FP3_evalM (u v t : ℝ) :
    (S2_FP3_sc : ℝ) * evalM u v t S2_FP3_MList =
      (S2_Cbase : ℝ) * S2_FP3_val u v := by
  have hm := S2_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FP3_MList]
  rw [evalM_matToM u v t S2_FP3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FP3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FP3_sc : ℝ) * (S2_FP3_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FP3_sc S2_FP3_den S2_Cbase; norm_num
  dsimp [S2_FP3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FP3_sc : ℝ) * ((((S2_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FP3_sc : ℝ) * (S2_FP3_den : ℝ) *
          ((((S2_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FP4_den : ℤ := 18446744073709551616
private def S2_FP4_W : ℤ := 4398046511104
private def S2_FP4_sc : ℤ := 37537500
private def S2_FP4_dk : List ℤ := [34062566063789088, 35054505319336568]
private def S2_FP4_M0 : List ℤ := [14991734893576, -11146176825]
private def S2_FP4_M1 : List ℤ := [-11146176825, 15052337818806]
private def S2_FP4_B0 : List ℤ := [16384]
private def S2_FP4_B1 : List ℤ := [-88, 16384]
private def S2_FP4_Ms : List (List ℤ) := [S2_FP4_M0, S2_FP4_M1]
private def S2_FP4_Bs : List (List ℤ) := [S2_FP4_B0, S2_FP4_B1]
private def S2_FP4_MList : List Mon4 := matToM S2_FP4_Ms

private theorem S2_FP4_meta_ok :
    (decide (0 < S2_FP4_den) && decide (0 < S2_FP4_W) &&
      (S2_FP4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FP4_Ms.length = 2) && decide (S2_FP4_Bs.length = 2) &&
      sqMatOK 2 S2_FP4_Ms && symMat 2 S2_FP4_Ms &&
      rowBatchOK S2_FP4_W S2_FP4_Bs S2_FP4_dk 0 S2_FP4_Ms S2_FP4_Bs) = true := by decide +kernel

private lemma S2_FP4_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S2_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP4_den : ℝ) * w a * w b :=
  fBlock_psd S2_FP4_meta_ok w

noncomputable def S2_FP4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S2_FP4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FP4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FP4_sym (a b : ℝ) :
    S2_FP4_val a b = S2_FP4_val b a := by
  have hm := S2_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FP4_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S2_FP4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S2_FP4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FP4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FP4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FP4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FP4_evalM (u v t : ℝ) :
    (S2_FP4_sc : ℝ) * evalM u v t S2_FP4_MList =
      (S2_Cbase : ℝ) * S2_FP4_val u v := by
  have hm := S2_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FP4_MList]
  rw [evalM_matToM u v t S2_FP4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FP4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FP4_sc : ℝ) * (S2_FP4_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FP4_sc S2_FP4_den S2_Cbase; norm_num
  dsimp [S2_FP4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FP4_sc : ℝ) * ((((S2_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FP4_sc : ℝ) * (S2_FP4_den : ℝ) *
          ((((S2_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FP5_den : ℤ := 9223372036854775808
private def S2_FP5_W : ℤ := 4398046511104
private def S2_FP5_sc : ℤ := 75075000
private def S2_FP5_dk : List ℤ := [17012195585796624]
private def S2_FP5_M0 : List ℤ := [7494702441533]
private def S2_FP5_B0 : List ℤ := [16384]
private def S2_FP5_Ms : List (List ℤ) := [S2_FP5_M0]
private def S2_FP5_Bs : List (List ℤ) := [S2_FP5_B0]
private def S2_FP5_MList : List Mon4 := matToM S2_FP5_Ms

private theorem S2_FP5_meta_ok :
    (decide (0 < S2_FP5_den) && decide (0 < S2_FP5_W) &&
      (S2_FP5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FP5_Ms.length = 1) && decide (S2_FP5_Bs.length = 1) &&
      sqMatOK 1 S2_FP5_Ms && symMat 1 S2_FP5_Ms &&
      rowBatchOK S2_FP5_W S2_FP5_Bs S2_FP5_dk 0 S2_FP5_Ms S2_FP5_Bs) = true := by decide +kernel

private lemma S2_FP5_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S2_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP5_den : ℝ) * w a * w b :=
  fBlock_psd S2_FP5_meta_ok w

noncomputable def S2_FP5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S2_FP5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FP5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FP5_sym (a b : ℝ) :
    S2_FP5_val a b = S2_FP5_val b a := by
  have hm := S2_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FP5_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S2_FP5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S2_FP5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FP5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FP5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FP5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FP5_evalM (u v t : ℝ) :
    (S2_FP5_sc : ℝ) * evalM u v t S2_FP5_MList =
      (S2_Cbase : ℝ) * S2_FP5_val u v := by
  have hm := S2_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FP5_MList]
  rw [evalM_matToM u v t S2_FP5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FP5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FP5_sc : ℝ) * (S2_FP5_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FP5_sc S2_FP5_den S2_Cbase; norm_num
  dsimp [S2_FP5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FP5_sc : ℝ) * ((((S2_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FP5_sc : ℝ) * (S2_FP5_den : ℝ) *
          ((((S2_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FP5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FR0_den : ℤ := 4611686018427387904
private def S2_FR0_W : ℤ := 18014398509481984
private def S2_FR0_sc : ℤ := 150150000
private def S2_FR0_dk : List ℤ := [1150955807081964765184, 26560100691189002403840, 40638136113581522944, 733680192654934016, 677739811791962112, 234254363273461760]
private def S2_FR0_M0 : List ℤ := [4393776150343685, 15348009350979694, 30338564737387876, -4256427469799064, -48607177910214104, -44113450290391056]
private def S2_FR0_M1 : List ℤ := [15348009350979694, 154973905916816576, 14955706335645814, 41490438419841480, -70078945567929840, -62972807241670096]
private def S2_FR0_M2 : List ℤ := [30338564737387876, 14955706335645814, 291706289075428160, -80116804769626736, -425827862882784768, -387042249380373824]
private def S2_FR0_M3 : List ℤ := [-4256427469799064, 41490438419841480, -80116804769626736, 35497145136194928, 102696299408823648, 93552040567595280]
private def S2_FR0_M4 : List ℤ := [-48607177910214104, -70078945567929840, -425827862882784768, 102696299408823648, 636735603004746368, 578504037322417920]
private def S2_FR0_M5 : List ℤ := [-44113450290391056, -62972807241670096, -387042249380373824, 93552040567595280, 578504037322417920, 525611253768077056]
private def S2_FR0_B0 : List ℤ := [262144]
private def S2_FR0_B1 : List ℤ := [916375, 262144]
private def S2_FR0_B2 : List ℤ := [1811408, -235701, 262144]
private def S2_FR0_B3 : List ℤ := [-254136, 145846, -36303, 262144]
private def S2_FR0_B4 : List ℤ := [-2902162, 258310, -316926, 268137, 262144]
private def S2_FR0_B5 : List ℤ := [-2633857, 236052, -318154, 100078, 142448, 262144]
private def S2_FR0_Ms : List (List ℤ) := [S2_FR0_M0, S2_FR0_M1, S2_FR0_M2, S2_FR0_M3, S2_FR0_M4, S2_FR0_M5]
private def S2_FR0_Bs : List (List ℤ) := [S2_FR0_B0, S2_FR0_B1, S2_FR0_B2, S2_FR0_B3, S2_FR0_B4, S2_FR0_B5]
private def S2_FR0_MList : List Mon4 := matToM S2_FR0_Ms

private theorem S2_FR0_meta_ok :
    (decide (0 < S2_FR0_den) && decide (0 < S2_FR0_W) &&
      (S2_FR0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FR0_Ms.length = 6) && decide (S2_FR0_Bs.length = 6) &&
      sqMatOK 6 S2_FR0_Ms && symMat 6 S2_FR0_Ms &&
      rowBatchOK S2_FR0_W S2_FR0_Bs S2_FR0_dk 0 S2_FR0_Ms S2_FR0_Bs) = true := by decide +kernel

private lemma S2_FR0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S2_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR0_den : ℝ) * w a * w b :=
  fBlock_psd S2_FR0_meta_ok w

noncomputable def S2_FR0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S2_FR0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FR0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FR0_sym (a b : ℝ) :
    S2_FR0_val a b = S2_FR0_val b a := by
  have hm := S2_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FR0_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S2_FR0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S2_FR0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FR0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FR0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FR0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FR0_evalM (u v t : ℝ) :
    (S2_FR0_sc : ℝ) * evalM u v t S2_FR0_MList =
      (S2_Cbase : ℝ) * S2_FR0_val u v := by
  have hm := S2_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FR0_MList]
  rw [evalM_matToM u v t S2_FR0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FR0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FR0_sc : ℝ) * (S2_FR0_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FR0_sc S2_FR0_den S2_Cbase; norm_num
  dsimp [S2_FR0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FR0_sc : ℝ) * ((((S2_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FR0_sc : ℝ) * (S2_FR0_den : ℝ) *
          ((((S2_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FR1_den : ℤ := 1152921504606846976
private def S2_FR1_W : ℤ := 18014398509481984
private def S2_FR1_sc : ℤ := 600600000
private def S2_FR1_dk : List ℤ := [10560335273229807517696, 15422769120480933707776, 11001906462221947371520, 438890959455911936, 76881208654430208]
private def S2_FR1_M0 : List ℤ := [40285289135926208, -10305979850871420, -8195488651894712, 8762631883773238, 6503408767434191]
private def S2_FR1_M1 : List ℤ := [-10305979850871420, 61470581266606624, 54661990728449440, -30233887937175024, -60346649639130736]
private def S2_FR1_M2 : List ℤ := [-8195488651894712, 54661990728449440, 90602277441123520, 49487605748574064, -2650416309809595]
private def S2_FR1_M3 : List ℤ := [8762631883773238, -30233887937175024, 49487605748574064, 153869289223738432, 122219658262455376]
private def S2_FR1_M4 : List ℤ := [6503408767434191, -60346649639130736, -2650416309809595, 122219658262455376, 121811775641200096]
private def S2_FR1_B0 : List ℤ := [262144]
private def S2_FR1_B1 : List ℤ := [-67064, 262144]
private def S2_FR1_B2 : List ℤ := [-53331, 234216, 262144]
private def S2_FR1_B3 : List ℤ := [57021, -124725, 476457, 262144]
private def S2_FR1_B4 : List ℤ := [42320, -261474, 319201, 221619, 262144]
private def S2_FR1_Ms : List (List ℤ) := [S2_FR1_M0, S2_FR1_M1, S2_FR1_M2, S2_FR1_M3, S2_FR1_M4]
private def S2_FR1_Bs : List (List ℤ) := [S2_FR1_B0, S2_FR1_B1, S2_FR1_B2, S2_FR1_B3, S2_FR1_B4]
private def S2_FR1_MList : List Mon4 := matToM S2_FR1_Ms

private theorem S2_FR1_meta_ok :
    (decide (0 < S2_FR1_den) && decide (0 < S2_FR1_W) &&
      (S2_FR1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FR1_Ms.length = 5) && decide (S2_FR1_Bs.length = 5) &&
      sqMatOK 5 S2_FR1_Ms && symMat 5 S2_FR1_Ms &&
      rowBatchOK S2_FR1_W S2_FR1_Bs S2_FR1_dk 0 S2_FR1_Ms S2_FR1_Bs) = true := by decide +kernel

private lemma S2_FR1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S2_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR1_den : ℝ) * w a * w b :=
  fBlock_psd S2_FR1_meta_ok w

noncomputable def S2_FR1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S2_FR1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FR1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FR1_sym (a b : ℝ) :
    S2_FR1_val a b = S2_FR1_val b a := by
  have hm := S2_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FR1_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S2_FR1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S2_FR1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FR1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FR1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FR1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FR1_evalM (u v t : ℝ) :
    (S2_FR1_sc : ℝ) * evalM u v t S2_FR1_MList =
      (S2_Cbase : ℝ) * S2_FR1_val u v := by
  have hm := S2_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FR1_MList]
  rw [evalM_matToM u v t S2_FR1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FR1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FR1_sc : ℝ) * (S2_FR1_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FR1_sc S2_FR1_den S2_Cbase; norm_num
  dsimp [S2_FR1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FR1_sc : ℝ) * ((((S2_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FR1_sc : ℝ) * (S2_FR1_den : ℝ) *
          ((((S2_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FR2_den : ℤ := 4611686018427387904
private def S2_FR2_W : ℤ := 4398046511104
private def S2_FR2_sc : ℤ := 150150000
private def S2_FR2_dk : List ℤ := [1149589958220882640896, 9121739267416064, 19194961584357376, 24936871118831616]
private def S2_FR2_M0 : List ℤ := [70168630903655440, -14210943792470460, -30444836611641636, 25391098027776192]
private def S2_FR2_M1 : List ℤ := [-14210943792470460, 2881997203046499, 6166113491476166, -5142742641117708]
private def S2_FR2_M2 : List ℤ := [-30444836611641636, 6166113491476166, 13214445516043652, -11016381089907072]
private def S2_FR2_M3 : List ℤ := [25391098027776192, -5142742641117708, -11016381089907072, 9193788594901026]
private def S2_FR2_B0 : List ℤ := [16384]
private def S2_FR2_B1 : List ℤ := [-3318, 16384]
private def S2_FR2_B2 : List ℤ := [-7109, -850, 16384]
private def S2_FR2_B3 : List ℤ := [5929, -4673, 11647, 16384]
private def S2_FR2_Ms : List (List ℤ) := [S2_FR2_M0, S2_FR2_M1, S2_FR2_M2, S2_FR2_M3]
private def S2_FR2_Bs : List (List ℤ) := [S2_FR2_B0, S2_FR2_B1, S2_FR2_B2, S2_FR2_B3]
private def S2_FR2_MList : List Mon4 := matToM S2_FR2_Ms

private theorem S2_FR2_meta_ok :
    (decide (0 < S2_FR2_den) && decide (0 < S2_FR2_W) &&
      (S2_FR2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FR2_Ms.length = 4) && decide (S2_FR2_Bs.length = 4) &&
      sqMatOK 4 S2_FR2_Ms && symMat 4 S2_FR2_Ms &&
      rowBatchOK S2_FR2_W S2_FR2_Bs S2_FR2_dk 0 S2_FR2_Ms S2_FR2_Bs) = true := by decide +kernel

private lemma S2_FR2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S2_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR2_den : ℝ) * w a * w b :=
  fBlock_psd S2_FR2_meta_ok w

noncomputable def S2_FR2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S2_FR2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FR2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FR2_sym (a b : ℝ) :
    S2_FR2_val a b = S2_FR2_val b a := by
  have hm := S2_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FR2_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S2_FR2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S2_FR2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FR2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FR2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FR2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FR2_evalM (u v t : ℝ) :
    (S2_FR2_sc : ℝ) * evalM u v t S2_FR2_MList =
      (S2_Cbase : ℝ) * S2_FR2_val u v := by
  have hm := S2_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FR2_MList]
  rw [evalM_matToM u v t S2_FR2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FR2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FR2_sc : ℝ) * (S2_FR2_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FR2_sc S2_FR2_den S2_Cbase; norm_num
  dsimp [S2_FR2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FR2_sc : ℝ) * ((((S2_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FR2_sc : ℝ) * (S2_FR2_den : ℝ) *
          ((((S2_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FR3_den : ℤ := 9223372036854775808
private def S2_FR3_W : ℤ := 4398046511104
private def S2_FR3_sc : ℤ := 75075000
private def S2_FR3_dk : List ℤ := [306419707940511744000, 6672444727862675456, 937402465936211968]
private def S2_FR3_M0 : List ℤ := [18708831112654300, -3683247322050006, 41577026923091312]
private def S2_FR3_M1 : List ℤ := [-3683247322050006, 1139089117220943, -5559043481544646]
private def S2_FR3_M2 : List ℤ := [41577026923091312, -5559043481544646, 109466210276730096]
private def S2_FR3_B0 : List ℤ := [16384]
private def S2_FR3_B1 : List ℤ := [-3227, 16384]
private def S2_FR3_B2 : List ℤ := [36423, 105771, 16384]
private def S2_FR3_Ms : List (List ℤ) := [S2_FR3_M0, S2_FR3_M1, S2_FR3_M2]
private def S2_FR3_Bs : List (List ℤ) := [S2_FR3_B0, S2_FR3_B1, S2_FR3_B2]
private def S2_FR3_MList : List Mon4 := matToM S2_FR3_Ms

private theorem S2_FR3_meta_ok :
    (decide (0 < S2_FR3_den) && decide (0 < S2_FR3_W) &&
      (S2_FR3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FR3_Ms.length = 3) && decide (S2_FR3_Bs.length = 3) &&
      sqMatOK 3 S2_FR3_Ms && symMat 3 S2_FR3_Ms &&
      rowBatchOK S2_FR3_W S2_FR3_Bs S2_FR3_dk 0 S2_FR3_Ms S2_FR3_Bs) = true := by decide +kernel

private lemma S2_FR3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S2_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR3_den : ℝ) * w a * w b :=
  fBlock_psd S2_FR3_meta_ok w

noncomputable def S2_FR3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S2_FR3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FR3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FR3_sym (a b : ℝ) :
    S2_FR3_val a b = S2_FR3_val b a := by
  have hm := S2_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FR3_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S2_FR3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S2_FR3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FR3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FR3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FR3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FR3_evalM (u v t : ℝ) :
    (S2_FR3_sc : ℝ) * evalM u v t S2_FR3_MList =
      (S2_Cbase : ℝ) * S2_FR3_val u v := by
  have hm := S2_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FR3_MList]
  rw [evalM_matToM u v t S2_FR3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FR3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FR3_sc : ℝ) * (S2_FR3_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FR3_sc S2_FR3_den S2_Cbase; norm_num
  dsimp [S2_FR3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FR3_sc : ℝ) * ((((S2_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FR3_sc : ℝ) * (S2_FR3_den : ℝ) *
          ((((S2_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FR4_den : ℤ := 18446744073709551616
private def S2_FR4_W : ℤ := 4398046511104
private def S2_FR4_sc : ℤ := 37537500
private def S2_FR4_dk : List ℤ := [34030987256960032, 34633118427939044]
private def S2_FR4_M0 : List ℤ := [14989807476167, -4442717938]
private def S2_FR4_M1 : List ℤ := [-4442717938, 15026568148880]
private def S2_FR4_B0 : List ℤ := [16384]
private def S2_FR4_B1 : List ℤ := [-35, 16384]
private def S2_FR4_Ms : List (List ℤ) := [S2_FR4_M0, S2_FR4_M1]
private def S2_FR4_Bs : List (List ℤ) := [S2_FR4_B0, S2_FR4_B1]
private def S2_FR4_MList : List Mon4 := matToM S2_FR4_Ms

private theorem S2_FR4_meta_ok :
    (decide (0 < S2_FR4_den) && decide (0 < S2_FR4_W) &&
      (S2_FR4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FR4_Ms.length = 2) && decide (S2_FR4_Bs.length = 2) &&
      sqMatOK 2 S2_FR4_Ms && symMat 2 S2_FR4_Ms &&
      rowBatchOK S2_FR4_W S2_FR4_Bs S2_FR4_dk 0 S2_FR4_Ms S2_FR4_Bs) = true := by decide +kernel

private lemma S2_FR4_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S2_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR4_den : ℝ) * w a * w b :=
  fBlock_psd S2_FR4_meta_ok w

noncomputable def S2_FR4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S2_FR4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FR4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FR4_sym (a b : ℝ) :
    S2_FR4_val a b = S2_FR4_val b a := by
  have hm := S2_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FR4_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S2_FR4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S2_FR4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FR4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FR4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FR4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FR4_evalM (u v t : ℝ) :
    (S2_FR4_sc : ℝ) * evalM u v t S2_FR4_MList =
      (S2_Cbase : ℝ) * S2_FR4_val u v := by
  have hm := S2_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FR4_MList]
  rw [evalM_matToM u v t S2_FR4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FR4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FR4_sc : ℝ) * (S2_FR4_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FR4_sc S2_FR4_den S2_Cbase; norm_num
  dsimp [S2_FR4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FR4_sc : ℝ) * ((((S2_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FR4_sc : ℝ) * (S2_FR4_den : ℝ) *
          ((((S2_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_FR5_den : ℤ := 18446744073709551616
private def S2_FR5_W : ℤ := 4398046511104
private def S2_FR5_sc : ℤ := 37537500
private def S2_FR5_dk : List ℤ := [34022687277913120]
private def S2_FR5_M0 : List ℤ := [14989300885649]
private def S2_FR5_B0 : List ℤ := [16384]
private def S2_FR5_Ms : List (List ℤ) := [S2_FR5_M0]
private def S2_FR5_Bs : List (List ℤ) := [S2_FR5_B0]
private def S2_FR5_MList : List Mon4 := matToM S2_FR5_Ms

private theorem S2_FR5_meta_ok :
    (decide (0 < S2_FR5_den) && decide (0 < S2_FR5_W) &&
      (S2_FR5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S2_FR5_Ms.length = 1) && decide (S2_FR5_Bs.length = 1) &&
      sqMatOK 1 S2_FR5_Ms && symMat 1 S2_FR5_Ms &&
      rowBatchOK S2_FR5_W S2_FR5_Bs S2_FR5_dk 0 S2_FR5_Ms S2_FR5_Bs) = true := by decide +kernel

private lemma S2_FR5_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S2_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR5_den : ℝ) * w a * w b :=
  fBlock_psd S2_FR5_meta_ok w

noncomputable def S2_FR5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S2_FR5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S2_FR5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S2_FR5_sym (a b : ℝ) :
    S2_FR5_val a b = S2_FR5_val b a := by
  have hm := S2_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S2_FR5_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S2_FR5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S2_FR5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S2_FR5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S2_FR5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S2_FR5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S2_FR5_evalM (u v t : ℝ) :
    (S2_FR5_sc : ℝ) * evalM u v t S2_FR5_MList =
      (S2_Cbase : ℝ) * S2_FR5_val u v := by
  have hm := S2_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S2_FR5_MList]
  rw [evalM_matToM u v t S2_FR5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S2_FR5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S2_FR5_sc : ℝ) * (S2_FR5_den : ℝ) = (S2_Cbase : ℝ) := by
    unfold S2_FR5_sc S2_FR5_den S2_Cbase; norm_num
  dsimp [S2_FR5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S2_FR5_sc : ℝ) * ((((S2_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S2_FR5_sc : ℝ) * (S2_FR5_den : ℝ) *
          ((((S2_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S2_FR5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S2_P_base_0 : List Mon4 := [⟨0, 0, 0, -18242874746222970343500000⟩, ⟨0, 0, 1, 34394410221935157869475000⟩, ⟨0, 0, 2, 42853107858812500048800000⟩, ⟨0, 0, 3, 22323517159746964461300000⟩, ⟨0, 0, 4, 4502017988540872800000⟩, ⟨0, 0, 5, 9002636572769439600000⟩, ⟨0, 1, 0, 2549093339970147082612500⟩, ⟨0, 1, 1, -2990383505199526936500000⟩, ⟨0, 1, 2, -6652785307099269838500000⟩, ⟨0, 1, 3, -8731045174197053307600000⟩, ⟨0, 1, 4, -3347196900547500000⟩, ⟨0, 2, 0, 37513872773426508459000000⟩]
private def S2_P_base_1 : List Mon4 := [⟨0, 2, 1, -9982617749314749138600000⟩, ⟨0, 2, 2, -20378477919793187594400000⟩, ⟨0, 2, 3, 2221872925252421340900000⟩, ⟨0, 3, 0, -14623611053645147278725000⟩, ⟨0, 3, 1, -4280857366572915928800000⟩, ⟨0, 3, 2, 7808750178965378943300000⟩, ⟨0, 4, 0, -26202043187317894396500000⟩, ⟨0, 4, 1, 7143814776283949488725000⟩, ⟨0, 5, 0, -24100582468288320331837500⟩, ⟨1, 0, 0, 2549093339970147082612500⟩, ⟨1, 0, 1, -2990383505199526936500000⟩, ⟨1, 0, 2, -6652785307099269838500000⟩]
private def S2_P_base_2 : List Mon4 := [⟨1, 0, 3, -8731045174197053307600000⟩, ⟨1, 0, 4, -3347196900547500000⟩, ⟨1, 1, 0, 14109292427105777176275000⟩, ⟨1, 1, 1, -28559353885151716727100000⟩, ⟨1, 1, 2, -65848480352387079096750000⟩, ⟨1, 1, 3, 4988533350589664475600000⟩, ⟨1, 1, 4, -40492965816859756200000⟩, ⟨1, 2, 0, -11706148306006914935175000⟩, ⟨1, 2, 1, -213993970488135938100000⟩, ⟨1, 2, 2, 28231194202031327707200000⟩, ⟨1, 2, 3, 11380060668814438801200000⟩, ⟨1, 3, 0, -22655039497272313206075000⟩]
private def S2_P_base_3 : List Mon4 := [⟨1, 3, 1, -45001549738963854936900000⟩, ⟨1, 3, 2, -9867202029426674232300000⟩, ⟨1, 4, 0, 18524742793703417683912500⟩, ⟨1, 4, 1, -101971225291592765308200000⟩, ⟨1, 5, 0, 19974741678768182506200000⟩, ⟨2, 0, 0, 37513872773426508459000000⟩, ⟨2, 0, 1, -9982617749314749138600000⟩, ⟨2, 0, 2, -20378477919793187594400000⟩, ⟨2, 0, 3, 2221872925252421340900000⟩, ⟨2, 1, 0, -11706148306006914935175000⟩, ⟨2, 1, 1, -213993970488135938100000⟩, ⟨2, 1, 2, 28231194202031327707200000⟩]
private def S2_P_base_4 : List Mon4 := [⟨2, 1, 3, 11380060668814438801200000⟩, ⟨2, 2, 0, -55251699692403385871700000⟩, ⟨2, 2, 1, 53549004146012306131200000⟩, ⟨2, 2, 2, 8374115349827263436400000⟩, ⟨2, 2, 3, 94523882433495330515700000⟩, ⟨2, 3, 0, -2142051248866482954000000⟩, ⟨2, 3, 1, 143912530151458531963500000⟩, ⟨2, 3, 2, -13638778070897026947900000⟩, ⟨2, 4, 0, 55921422155410254943500000⟩, ⟨2, 4, 1, 202818162529475980386900000⟩, ⟨2, 5, 0, 44680240566488774622375000⟩, ⟨3, 0, 0, -14623611053645147278725000⟩]
private def S2_P_base_5 : List Mon4 := [⟨3, 0, 1, -4280857366572915928800000⟩, ⟨3, 0, 2, 7808750178965378943300000⟩, ⟨3, 1, 0, -22655039497272313206075000⟩, ⟨3, 1, 1, -45001549738963854936900000⟩, ⟨3, 1, 2, -9867202029426674232300000⟩, ⟨3, 2, 0, -2142051248866482954000000⟩, ⟨3, 2, 1, 143912530151458531963500000⟩, ⟨3, 2, 2, -13638778070897026947900000⟩, ⟨3, 3, 0, 8642164160203606707675000⟩, ⟨3, 3, 1, 497719080275048085554100000⟩, ⟨3, 3, 2, -239121841730235738374100000⟩, ⟨3, 4, 0, -123993200791905647577375000⟩]
private def S2_P_base_6 : List Mon4 := [⟨3, 4, 1, 429721121362416039756600000⟩, ⟨3, 5, 0, -122804611016612228954250000⟩, ⟨4, 0, 0, -26202043187317894396500000⟩, ⟨4, 0, 1, 7143814776283949488725000⟩, ⟨4, 1, 0, 18524742793703417683912500⟩, ⟨4, 1, 1, -101971225291592765308200000⟩, ⟨4, 2, 0, 55921422155410254943500000⟩, ⟨4, 2, 1, 202818162529475980386900000⟩, ⟨4, 3, 0, -123993200791905647577375000⟩, ⟨4, 3, 1, 429721121362416039756600000⟩, ⟨4, 4, 0, -440500404715434084021000000⟩, ⟨4, 4, 1, 504395557592558903045775000⟩]
private def S2_P_base_7 : List Mon4 := [⟨4, 5, 0, -292747252420211143092037500⟩, ⟨5, 0, 0, -24100582468288320331837500⟩, ⟨5, 1, 0, 19974741678768182506200000⟩, ⟨5, 2, 0, 44680240566488774622375000⟩, ⟨5, 3, 0, -122804611016612228954250000⟩, ⟨5, 4, 0, -292747252420211143092037500⟩, ⟨5, 5, 0, -125845300312322414173350000⟩]
def S2_P_base_qs : List (List Mon4) := [S2_P_base_0, S2_P_base_1, S2_P_base_2, S2_P_base_3, S2_P_base_4, S2_P_base_5, S2_P_base_6, S2_P_base_7]
private def S2_R_base_0 : List Mon4 := [⟨0, 0, 0, -9875531761311623394487500⟩, ⟨0, 0, 1, 19984461472099691053987500⟩, ⟨0, 0, 2, 21067138421182635681900000⟩, ⟨0, 0, 3, 5607008765490185303250000⟩, ⟨0, 0, 4, 4501439185092950100000⟩, ⟨0, 0, 5, 9002574111920789400000⟩, ⟨0, 1, 0, 4438276647720516025425000⟩, ⟨0, 1, 1, -5360212120324662250650000⟩, ⟨0, 1, 2, -4267545086730682356600000⟩, ⟨0, 1, 3, -1106079170811616801800000⟩, ⟨0, 1, 4, -1334148196781400000⟩, ⟨0, 2, 0, 19661322282944372305275000⟩]
private def S2_R_base_1 : List Mon4 := [⟨0, 2, 1, -10078326494553590548275000⟩, ⟨0, 2, 2, -9138082995290890340700000⟩, ⟨0, 2, 3, 12496834402644221980350000⟩, ⟨0, 3, 0, -6585348830363315062050000⟩, ⟨0, 3, 1, 4433277331285494141450000⟩, ⟨0, 3, 2, 7624945403592993676200000⟩, ⟨0, 4, 0, -11869097300558502742237500⟩, ⟨0, 4, 1, 13272946498884191106487500⟩, ⟨0, 5, 0, -2811161359000146427275000⟩, ⟨1, 0, 0, 4438276647720516025425000⟩, ⟨1, 0, 1, -5360212120324662250650000⟩, ⟨1, 0, 2, -4267545086730682356600000⟩]
private def S2_R_base_2 : List Mon4 := [⟨1, 0, 3, -1106079170811616801800000⟩, ⟨1, 0, 4, -1334148196781400000⟩, ⟨1, 1, 0, 2852702681074774590562500⟩, ⟨1, 1, 1, -5471597080067419876575000⟩, ⟨1, 1, 2, -15960075014810800924050000⟩, ⟨1, 1, 3, 324062705161077382500000⟩, ⟨1, 1, 4, -40500392144495283000000⟩, ⟨1, 2, 0, 4546196608974344524200000⟩, ⟨1, 2, 1, 41787557994990278671200000⟩, ⟨1, 2, 2, 5169920059776946273800000⟩, ⟨1, 2, 3, -1669375420915070068200000⟩, ⟨1, 3, 0, 17511902391290267285325000⟩]
private def S2_R_base_3 : List Mon4 := [⟨1, 3, 1, 374244241940548154175000⟩, ⟨1, 3, 2, -39030356344645204989450000⟩, ⟨1, 4, 0, -14029789234333537890225000⟩, ⟨1, 4, 1, -52746124148578800289350000⟩, ⟨1, 5, 0, -23499932253982891294087500⟩, ⟨2, 0, 0, 19661322282944372305275000⟩, ⟨2, 0, 1, -10078326494553590548275000⟩, ⟨2, 0, 2, -9138082995290890340700000⟩, ⟨2, 0, 3, 12496834402644221980350000⟩, ⟨2, 1, 0, 4546196608974344524200000⟩, ⟨2, 1, 1, 41787557994990278671200000⟩, ⟨2, 1, 2, 5169920059776946273800000⟩]
private def S2_R_base_4 : List Mon4 := [⟨2, 1, 3, -1669375420915070068200000⟩, ⟨2, 2, 0, 6543855324259066939125000⟩, ⟨2, 2, 1, 59386252862512113938400000⟩, ⟨2, 2, 2, 2964599798689025897400000⟩, ⟨2, 2, 3, 32933425555920920080050000⟩, ⟨2, 3, 0, -41023353670788421132200000⟩, ⟨2, 3, 1, 22278177215452360402200000⟩, ⟨2, 3, 2, 1699916360483493952800000⟩, ⟨2, 4, 0, -48619899006824117973000000⟩, ⟨2, 4, 1, 54263084157689445913875000⟩, ⟨2, 5, 0, -18459797655460415954700000⟩, ⟨3, 0, 0, -6585348830363315062050000⟩]
private def S2_R_base_5 : List Mon4 := [⟨3, 0, 1, 4433277331285494141450000⟩, ⟨3, 0, 2, 7624945403592993676200000⟩, ⟨3, 1, 0, 17511902391290267285325000⟩, ⟨3, 1, 1, 374244241940548154175000⟩, ⟨3, 1, 2, -39030356344645204989450000⟩, ⟨3, 2, 0, -41023353670788421132200000⟩, ⟨3, 2, 1, 22278177215452360402200000⟩, ⟨3, 2, 2, 1699916360483493952800000⟩, ⟨3, 3, 0, -47058578884473744137550000⟩, ⟨3, 3, 1, 85237950291749559629325000⟩, ⟨3, 3, 2, -95890917819381326992350000⟩, ⟨3, 4, 0, -13502119976040463117350000⟩]
private def S2_R_base_6 : List Mon4 := [⟨3, 4, 1, 76265461198932601145550000⟩, ⟨3, 5, 0, -11531221278979595868675000⟩, ⟨4, 0, 0, -11869097300558502742237500⟩, ⟨4, 0, 1, 13272946498884191106487500⟩, ⟨4, 1, 0, -14029789234333537890225000⟩, ⟨4, 1, 1, -52746124148578800289350000⟩, ⟨4, 2, 0, -48619899006824117973000000⟩, ⟨4, 2, 1, 54263084157689445913875000⟩, ⟨4, 3, 0, -13502119976040463117350000⟩, ⟨4, 3, 1, 76265461198932601145550000⟩, ⟨4, 4, 0, 5091150242042093566837500⟩, ⟨4, 4, 1, 141606986213956487962237500⟩]
private def S2_R_base_7 : List Mon4 := [⟨4, 5, 0, 12220489853489244702375000⟩, ⟨5, 0, 0, -2811161359000146427275000⟩, ⟨5, 1, 0, -23499932253982891294087500⟩, ⟨5, 2, 0, -18459797655460415954700000⟩, ⟨5, 3, 0, -11531221278979595868675000⟩, ⟨5, 4, 0, 12220489853489244702375000⟩, ⟨5, 5, 0, -1077349676909237068837500⟩]
def S2_R_base_qs : List (List Mon4) := [S2_R_base_0, S2_R_base_1, S2_R_base_2, S2_R_base_3, S2_R_base_4, S2_R_base_5, S2_R_base_6, S2_R_base_7]

noncomputable def S2_P_fn (a b c : ℝ) : ℝ := S2_FP0_val a b * projectedPower a b c 0 + S2_FP1_val a b * projectedPower a b c 1 + S2_FP2_val a b * projectedPower a b c 2 + S2_FP3_val a b * projectedPower a b c 3 + S2_FP4_val a b * projectedPower a b c 4 + S2_FP5_val a b * projectedPower a b c 5

lemma S2_P_sym (a b c : ℝ) : S2_P_fn a b c = S2_P_fn b a c := by
  dsimp [S2_P_fn]
  rw [S2_FP0_sym a b, projectedPower_swapUV_0 a b c, S2_FP1_sym a b, projectedPower_swapUV_1 a b c, S2_FP2_sym a b, projectedPower_swapUV_2 a b c, S2_FP3_sym a b, projectedPower_swapUV_3 a b c, S2_FP4_sym a b, projectedPower_swapUV_4 a b c, S2_FP5_sym a b, projectedPower_swapUV_5 a b c]

lemma S2_P_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S2_P_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S2_P_fn, S2_FP0_val, S2_FP1_val, S2_FP2_val, S2_FP3_val, S2_FP4_val, S2_FP5_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S2_FP0_psd (n := 6) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S2_FP1_psd (n := 5) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S2_FP2_psd (n := 4) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S2_FP3_psd (n := 3) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S2_FP4_psd (n := 2) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S2_FP5_psd (n := 1) (k := 5)
  linarith only [h0, h1, h2, h3, h4, h5]

private def S2_P_raw_qs : List (List Mon4) := mulTermsByM S2_FP0_MList (scaleM S2_FP0_sc q0_r) ++ mulTermsByM S2_FP1_MList (scaleM S2_FP1_sc q1_r) ++ mulTermsByM S2_FP2_MList (scaleM S2_FP2_sc q2_r) ++ mulTermsByM S2_FP3_MList (scaleM S2_FP3_sc q3_r) ++ mulTermsByM S2_FP4_MList (scaleM S2_FP4_sc q4_r) ++ mulTermsByM S2_FP5_MList (scaleM S2_FP5_sc q5_r)

private theorem S2_P_raw_bounds :
    (S2_P_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S2_P_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S2_P_raw_qs.length ≤ 1024 ∧ S2_P_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S2_P_raw_qs) (toSTreeM S2_P_base_qs) = true := by decide +kernel

lemma S2_P_base_eq (u v t : ℝ) :
    evalMM u v t S2_P_base_qs = (S2_Cbase : ℝ) * S2_P_fn u v t := by
  have hb := S2_P_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S2_FP0_MList (scaleM S2_FP0_sc q0_r)) =
      (S2_Cbase : ℝ) * (S2_FP0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S2_FP0_evalM u v t
    calc ((S2_FP0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S2_FP0_MList
        = projectedPower u v t 0 * ((S2_FP0_sc : ℝ) * evalM u v t S2_FP0_MList) := by ring
      _ = projectedPower u v t 0 * ((S2_Cbase : ℝ) * S2_FP0_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FP0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S2_FP1_MList (scaleM S2_FP1_sc q1_r)) =
      (S2_Cbase : ℝ) * (S2_FP1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S2_FP1_evalM u v t
    calc ((S2_FP1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S2_FP1_MList
        = projectedPower u v t 1 * ((S2_FP1_sc : ℝ) * evalM u v t S2_FP1_MList) := by ring
      _ = projectedPower u v t 1 * ((S2_Cbase : ℝ) * S2_FP1_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FP1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S2_FP2_MList (scaleM S2_FP2_sc q2_r)) =
      (S2_Cbase : ℝ) * (S2_FP2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S2_FP2_evalM u v t
    calc ((S2_FP2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S2_FP2_MList
        = projectedPower u v t 2 * ((S2_FP2_sc : ℝ) * evalM u v t S2_FP2_MList) := by ring
      _ = projectedPower u v t 2 * ((S2_Cbase : ℝ) * S2_FP2_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FP2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S2_FP3_MList (scaleM S2_FP3_sc q3_r)) =
      (S2_Cbase : ℝ) * (S2_FP3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S2_FP3_evalM u v t
    calc ((S2_FP3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S2_FP3_MList
        = projectedPower u v t 3 * ((S2_FP3_sc : ℝ) * evalM u v t S2_FP3_MList) := by ring
      _ = projectedPower u v t 3 * ((S2_Cbase : ℝ) * S2_FP3_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FP3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S2_FP4_MList (scaleM S2_FP4_sc q4_r)) =
      (S2_Cbase : ℝ) * (S2_FP4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S2_FP4_evalM u v t
    calc ((S2_FP4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S2_FP4_MList
        = projectedPower u v t 4 * ((S2_FP4_sc : ℝ) * evalM u v t S2_FP4_MList) := by ring
      _ = projectedPower u v t 4 * ((S2_Cbase : ℝ) * S2_FP4_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FP4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S2_FP5_MList (scaleM S2_FP5_sc q5_r)) =
      (S2_Cbase : ℝ) * (S2_FP5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S2_FP5_evalM u v t
    calc ((S2_FP5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S2_FP5_MList
        = projectedPower u v t 5 * ((S2_FP5_sc : ℝ) * evalM u v t S2_FP5_MList) := by ring
      _ = projectedPower u v t 5 * ((S2_Cbase : ℝ) * S2_FP5_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FP5_val u v * projectedPower u v t 5) := by ring
  dsimp [S2_P_raw_qs, S2_P_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5]


noncomputable def S2_R_fn (a b c : ℝ) : ℝ := S2_FR0_val a b * projectedPower a b c 0 + S2_FR1_val a b * projectedPower a b c 1 + S2_FR2_val a b * projectedPower a b c 2 + S2_FR3_val a b * projectedPower a b c 3 + S2_FR4_val a b * projectedPower a b c 4 + S2_FR5_val a b * projectedPower a b c 5

lemma S2_R_sym (a b c : ℝ) : S2_R_fn a b c = S2_R_fn b a c := by
  dsimp [S2_R_fn]
  rw [S2_FR0_sym a b, projectedPower_swapUV_0 a b c, S2_FR1_sym a b, projectedPower_swapUV_1 a b c, S2_FR2_sym a b, projectedPower_swapUV_2 a b c, S2_FR3_sym a b, projectedPower_swapUV_3 a b c, S2_FR4_sym a b, projectedPower_swapUV_4 a b c, S2_FR5_sym a b, projectedPower_swapUV_5 a b c]

lemma S2_R_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S2_R_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S2_R_fn, S2_FR0_val, S2_FR1_val, S2_FR2_val, S2_FR3_val, S2_FR4_val, S2_FR5_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S2_FR0_psd (n := 6) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S2_FR1_psd (n := 5) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S2_FR2_psd (n := 4) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S2_FR3_psd (n := 3) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S2_FR4_psd (n := 2) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S2_FR5_psd (n := 1) (k := 5)
  linarith only [h0, h1, h2, h3, h4, h5]

private def S2_R_raw_qs : List (List Mon4) := mulTermsByM S2_FR0_MList (scaleM S2_FR0_sc q0_r) ++ mulTermsByM S2_FR1_MList (scaleM S2_FR1_sc q1_r) ++ mulTermsByM S2_FR2_MList (scaleM S2_FR2_sc q2_r) ++ mulTermsByM S2_FR3_MList (scaleM S2_FR3_sc q3_r) ++ mulTermsByM S2_FR4_MList (scaleM S2_FR4_sc q4_r) ++ mulTermsByM S2_FR5_MList (scaleM S2_FR5_sc q5_r)

private theorem S2_R_raw_bounds :
    (S2_R_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S2_R_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S2_R_raw_qs.length ≤ 1024 ∧ S2_R_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S2_R_raw_qs) (toSTreeM S2_R_base_qs) = true := by decide +kernel

lemma S2_R_base_eq (u v t : ℝ) :
    evalMM u v t S2_R_base_qs = (S2_Cbase : ℝ) * S2_R_fn u v t := by
  have hb := S2_R_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S2_FR0_MList (scaleM S2_FR0_sc q0_r)) =
      (S2_Cbase : ℝ) * (S2_FR0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S2_FR0_evalM u v t
    calc ((S2_FR0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S2_FR0_MList
        = projectedPower u v t 0 * ((S2_FR0_sc : ℝ) * evalM u v t S2_FR0_MList) := by ring
      _ = projectedPower u v t 0 * ((S2_Cbase : ℝ) * S2_FR0_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FR0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S2_FR1_MList (scaleM S2_FR1_sc q1_r)) =
      (S2_Cbase : ℝ) * (S2_FR1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S2_FR1_evalM u v t
    calc ((S2_FR1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S2_FR1_MList
        = projectedPower u v t 1 * ((S2_FR1_sc : ℝ) * evalM u v t S2_FR1_MList) := by ring
      _ = projectedPower u v t 1 * ((S2_Cbase : ℝ) * S2_FR1_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FR1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S2_FR2_MList (scaleM S2_FR2_sc q2_r)) =
      (S2_Cbase : ℝ) * (S2_FR2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S2_FR2_evalM u v t
    calc ((S2_FR2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S2_FR2_MList
        = projectedPower u v t 2 * ((S2_FR2_sc : ℝ) * evalM u v t S2_FR2_MList) := by ring
      _ = projectedPower u v t 2 * ((S2_Cbase : ℝ) * S2_FR2_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FR2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S2_FR3_MList (scaleM S2_FR3_sc q3_r)) =
      (S2_Cbase : ℝ) * (S2_FR3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S2_FR3_evalM u v t
    calc ((S2_FR3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S2_FR3_MList
        = projectedPower u v t 3 * ((S2_FR3_sc : ℝ) * evalM u v t S2_FR3_MList) := by ring
      _ = projectedPower u v t 3 * ((S2_Cbase : ℝ) * S2_FR3_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FR3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S2_FR4_MList (scaleM S2_FR4_sc q4_r)) =
      (S2_Cbase : ℝ) * (S2_FR4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S2_FR4_evalM u v t
    calc ((S2_FR4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S2_FR4_MList
        = projectedPower u v t 4 * ((S2_FR4_sc : ℝ) * evalM u v t S2_FR4_MList) := by ring
      _ = projectedPower u v t 4 * ((S2_Cbase : ℝ) * S2_FR4_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FR4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S2_FR5_MList (scaleM S2_FR5_sc q5_r)) =
      (S2_Cbase : ℝ) * (S2_FR5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S2_FR5_evalM u v t
    calc ((S2_FR5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S2_FR5_MList
        = projectedPower u v t 5 * ((S2_FR5_sc : ℝ) * evalM u v t S2_FR5_MList) := by ring
      _ = projectedPower u v t 5 * ((S2_Cbase : ℝ) * S2_FR5_val u v) := by rw [hm]
      _ = (S2_Cbase : ℝ) * (S2_FR5_val u v * projectedPower u v t 5) := by ring
  dsimp [S2_R_raw_qs, S2_R_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5]

end Sphere.Work.M604
