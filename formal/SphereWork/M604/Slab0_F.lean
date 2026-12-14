import SphereWork.M604.QPolys
import SphereWork.M604.Helpers

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S0_Ctot : ℤ := 166186717360049350508544000000
def S0_Cbase : ℤ := 2769778622667489175142400000
lemma S0_Ctot_pos : (0 : ℝ) < (S0_Ctot : ℝ) := by unfold S0_Ctot; norm_num
lemma S0_Cbase_pos : (0 : ℝ) < (S0_Cbase : ℝ) := by unfold S0_Cbase; norm_num
lemma S0_Ctot_eq : (S0_Ctot : ℝ) = 60 * (S0_Cbase : ℝ) := by
  unfold S0_Ctot S0_Cbase; norm_num

private def S0_FP0_den : ℤ := 2305843009213693952
private def S0_FP0_W : ℤ := 18014398509481984
private def S0_FP0_sc : ℤ := 1201200000
private def S0_FP0_dk : List ℤ := [684390412485576228864, 34101453721304903450624, 433253727774834688, 4819926008461262848, 161066434262204416, 1739784957913464832]
private def S0_FP0_M0 : List ℤ := [2612356325235143, 8660797369060808, -2629453008149692, -41371350250681496, -6192666091776973, -2256853325306985]
private def S0_FP0_M1 : List ℤ := [8660797369060808, 158819403734083424, -22290374307269468, -173861521948855008, -10190723091924062, 159280754366238688]
private def S0_FP0_M2 : List ℤ := [-2629453008149692, -22290374307269468, 4066599427152751, 45496791025009888, 5155785626198786, -15123895198059028]
private def S0_FP0_M3 : List ℤ := [-41371350250681496, -173861521948855008, 45496791025009888, 665981087399756288, 95210921524163456, -11192584560601818]
private def S0_FP0_M4 : List ℤ := [-6192666091776973, -10190723091924062, 5155785626198786, 95210921524163456, 15516624868086744, 18629661826039588]
private def S0_FP0_M5 : List ℤ := [-2256853325306985, 159280754366238688, -15123895198059028, -11192584560601818, 18629661826039588, 215763818446835040]
private def S0_FP0_B0 : List ℤ := [262144]
private def S0_FP0_B1 : List ℤ := [869629, 262144]
private def S0_FP0_B2 : List ℤ := [-264023, -27341, 262144]
private def S0_FP0_B3 : List ℤ := [-4154087, -73790, 1568674, 262144]
private def S0_FP0_B4 : List ℤ := [-621804, 20862, -241855, 22033, 262144]
private def S0_FP0_B5 : List ℤ := [-226610, 336061, -595748, 128808, 168923, 262144]
private def S0_FP0_Ms : List (List ℤ) := [S0_FP0_M0, S0_FP0_M1, S0_FP0_M2, S0_FP0_M3, S0_FP0_M4, S0_FP0_M5]
private def S0_FP0_Bs : List (List ℤ) := [S0_FP0_B0, S0_FP0_B1, S0_FP0_B2, S0_FP0_B3, S0_FP0_B4, S0_FP0_B5]
private def S0_FP0_MList : List Mon4 := matToM S0_FP0_Ms

private theorem S0_FP0_meta_ok :
    (decide (0 < S0_FP0_den) && decide (0 < S0_FP0_W) &&
      (S0_FP0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FP0_Ms.length = 6) && decide (S0_FP0_Bs.length = 6) &&
      sqMatOK 6 S0_FP0_Ms && symMat 6 S0_FP0_Ms &&
      rowBatchOK S0_FP0_W S0_FP0_Bs S0_FP0_dk 0 S0_FP0_Ms S0_FP0_Bs) = true := by decide +kernel

private lemma S0_FP0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S0_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP0_den : ℝ) * w a * w b :=
  fBlock_psd S0_FP0_meta_ok w

noncomputable def S0_FP0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S0_FP0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FP0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FP0_sym (a b : ℝ) :
    S0_FP0_val a b = S0_FP0_val b a := by
  have hm := S0_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FP0_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S0_FP0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S0_FP0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FP0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FP0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FP0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FP0_evalM (u v t : ℝ) :
    (S0_FP0_sc : ℝ) * evalM u v t S0_FP0_MList =
      (S0_Cbase : ℝ) * S0_FP0_val u v := by
  have hm := S0_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FP0_MList]
  rw [evalM_matToM u v t S0_FP0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FP0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FP0_sc : ℝ) * (S0_FP0_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FP0_sc S0_FP0_den S0_Cbase; norm_num
  dsimp [S0_FP0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FP0_sc : ℝ) * ((((S0_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FP0_sc : ℝ) * (S0_FP0_den : ℝ) *
          ((((S0_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FP1_den : ℤ := 1152921504606846976
private def S0_FP1_W : ℤ := 18014398509481984
private def S0_FP1_sc : ℤ := 2402400000
private def S0_FP1_dk : List ℤ := [13993830520784464904192, 28872334925918560583680, 44407903096279213801472, 1537407154951028736, 16502702896840704]
private def S0_FP1_M0 : List ℤ := [53383034068309392, -23354637090240396, -53910799306627504, 5052778529184385, 20311151917451888]
private def S0_FP1_M1 : List ℤ := [-23354637090240396, 120357639702096720, 40453968926543864, -134522160628645904, -163951851184692928]
private def S0_FP1_M2 : List ℤ := [-53910799306627504, 40453968926543864, 226431505703797344, 284369939499564640, 184770548950483904]
private def S0_FP1_M3 : List ℤ := [5052778529184385, -134522160628645904, 284369939499564640, 725756030263310080, 606972123551948544]
private def S0_FP1_M4 : List ℤ := [20311151917451888, -163951851184692928, 184770548950483904, 606972123551948544, 535700890776567424]
private def S0_FP1_B0 : List ℤ := [262144]
private def S0_FP1_B1 : List ℤ := [-114688, 262144]
private def S0_FP1_B2 : List ℤ := [-264740, 40148, 262144]
private def S0_FP1_B3 : List ℤ := [24813, -314917, 479305, 262144]
private def S0_FP1_B4 : List ℤ := [99742, -369074, 354417, 229411, 262144]
private def S0_FP1_Ms : List (List ℤ) := [S0_FP1_M0, S0_FP1_M1, S0_FP1_M2, S0_FP1_M3, S0_FP1_M4]
private def S0_FP1_Bs : List (List ℤ) := [S0_FP1_B0, S0_FP1_B1, S0_FP1_B2, S0_FP1_B3, S0_FP1_B4]
private def S0_FP1_MList : List Mon4 := matToM S0_FP1_Ms

private theorem S0_FP1_meta_ok :
    (decide (0 < S0_FP1_den) && decide (0 < S0_FP1_W) &&
      (S0_FP1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FP1_Ms.length = 5) && decide (S0_FP1_Bs.length = 5) &&
      sqMatOK 5 S0_FP1_Ms && symMat 5 S0_FP1_Ms &&
      rowBatchOK S0_FP1_W S0_FP1_Bs S0_FP1_dk 0 S0_FP1_Ms S0_FP1_Bs) = true := by decide +kernel

private lemma S0_FP1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S0_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP1_den : ℝ) * w a * w b :=
  fBlock_psd S0_FP1_meta_ok w

noncomputable def S0_FP1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S0_FP1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FP1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FP1_sym (a b : ℝ) :
    S0_FP1_val a b = S0_FP1_val b a := by
  have hm := S0_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FP1_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S0_FP1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S0_FP1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FP1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FP1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FP1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FP1_evalM (u v t : ℝ) :
    (S0_FP1_sc : ℝ) * evalM u v t S0_FP1_MList =
      (S0_Cbase : ℝ) * S0_FP1_val u v := by
  have hm := S0_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FP1_MList]
  rw [evalM_matToM u v t S0_FP1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FP1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FP1_sc : ℝ) * (S0_FP1_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FP1_sc S0_FP1_den S0_Cbase; norm_num
  dsimp [S0_FP1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FP1_sc : ℝ) * ((((S0_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FP1_sc : ℝ) * (S0_FP1_den : ℝ) *
          ((((S0_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FP2_den : ℤ := 4611686018427387904
private def S0_FP2_W : ℤ := 18014398509481984
private def S0_FP2_sc : ℤ := 600600000
private def S0_FP2_dk : List ℤ := [43231632308146033131520, 48516826165316485120, 51042798975242469376, 561716817140121600]
private def S0_FP2_M0 : List ℤ := [164918817734602976, -10715857167625828, -66784795754419528, 8923469118225205]
private def S0_FP2_M1 : List ℤ := [-10715857167625828, 884598331302957, -2789102729576601, -14287191193986130]
private def S0_FP2_M2 : List ℤ := [-66784795754419528, -2789102729576601, 301817817193747904, 524722620887571456]
private def S0_FP2_M3 : List ℤ := [8923469118225205, -14287191193986130, 524722620887571456, 1016392903741109760]
private def S0_FP2_B0 : List ℤ := [262144]
private def S0_FP2_B1 : List ℤ := [-17034, 262144]
private def S0_FP2_B2 : List ℤ := [-106159, -10097033, 262144]
private def S0_FP2_B3 : List ℤ := [14184, -19415179, 495556, 262144]
private def S0_FP2_Ms : List (List ℤ) := [S0_FP2_M0, S0_FP2_M1, S0_FP2_M2, S0_FP2_M3]
private def S0_FP2_Bs : List (List ℤ) := [S0_FP2_B0, S0_FP2_B1, S0_FP2_B2, S0_FP2_B3]
private def S0_FP2_MList : List Mon4 := matToM S0_FP2_Ms

private theorem S0_FP2_meta_ok :
    (decide (0 < S0_FP2_den) && decide (0 < S0_FP2_W) &&
      (S0_FP2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FP2_Ms.length = 4) && decide (S0_FP2_Bs.length = 4) &&
      sqMatOK 4 S0_FP2_Ms && symMat 4 S0_FP2_Ms &&
      rowBatchOK S0_FP2_W S0_FP2_Bs S0_FP2_dk 0 S0_FP2_Ms S0_FP2_Bs) = true := by decide +kernel

private lemma S0_FP2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S0_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP2_den : ℝ) * w a * w b :=
  fBlock_psd S0_FP2_meta_ok w

noncomputable def S0_FP2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S0_FP2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FP2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FP2_sym (a b : ℝ) :
    S0_FP2_val a b = S0_FP2_val b a := by
  have hm := S0_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FP2_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S0_FP2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S0_FP2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FP2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FP2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FP2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FP2_evalM (u v t : ℝ) :
    (S0_FP2_sc : ℝ) * evalM u v t S0_FP2_MList =
      (S0_Cbase : ℝ) * S0_FP2_val u v := by
  have hm := S0_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FP2_MList]
  rw [evalM_matToM u v t S0_FP2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FP2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FP2_sc : ℝ) * (S0_FP2_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FP2_sc S0_FP2_den S0_Cbase; norm_num
  dsimp [S0_FP2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FP2_sc : ℝ) * ((((S0_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FP2_sc : ℝ) * (S0_FP2_den : ℝ) *
          ((((S0_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FP3_den : ℤ := 4611686018427387904
private def S0_FP3_W : ℤ := 18014398509481984
private def S0_FP3_sc : ℤ := 600600000
private def S0_FP3_dk : List ℤ := [11877219240860358541312, 586409818919123288064, 3765397493672574976]
private def S0_FP3_M0 : List ℤ := [45311223941551544, -11726688081811466, -20728365136659648]
private def S0_FP3_M1 : List ℤ := [-11726688081811466, 5275324317643977, 29493611542577884]
private def S0_FP3_M2 : List ℤ := [-20728365136659648, 29493611542577884, 269759465009029184]
private def S0_FP3_B0 : List ℤ := [262144]
private def S0_FP3_B1 : List ℤ := [-67849, 262144]
private def S0_FP3_B2 : List ℤ := [-119931, 2827560, 262144]
private def S0_FP3_Ms : List (List ℤ) := [S0_FP3_M0, S0_FP3_M1, S0_FP3_M2]
private def S0_FP3_Bs : List (List ℤ) := [S0_FP3_B0, S0_FP3_B1, S0_FP3_B2]
private def S0_FP3_MList : List Mon4 := matToM S0_FP3_Ms

private theorem S0_FP3_meta_ok :
    (decide (0 < S0_FP3_den) && decide (0 < S0_FP3_W) &&
      (S0_FP3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FP3_Ms.length = 3) && decide (S0_FP3_Bs.length = 3) &&
      sqMatOK 3 S0_FP3_Ms && symMat 3 S0_FP3_Ms &&
      rowBatchOK S0_FP3_W S0_FP3_Bs S0_FP3_dk 0 S0_FP3_Ms S0_FP3_Bs) = true := by decide +kernel

private lemma S0_FP3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S0_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP3_den : ℝ) * w a * w b :=
  fBlock_psd S0_FP3_meta_ok w

noncomputable def S0_FP3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S0_FP3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FP3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FP3_sym (a b : ℝ) :
    S0_FP3_val a b = S0_FP3_val b a := by
  have hm := S0_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FP3_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S0_FP3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S0_FP3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FP3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FP3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FP3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FP3_evalM (u v t : ℝ) :
    (S0_FP3_sc : ℝ) * evalM u v t S0_FP3_MList =
      (S0_Cbase : ℝ) * S0_FP3_val u v := by
  have hm := S0_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FP3_MList]
  rw [evalM_matToM u v t S0_FP3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FP3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FP3_sc : ℝ) * (S0_FP3_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FP3_sc S0_FP3_den S0_Cbase; norm_num
  dsimp [S0_FP3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FP3_sc : ℝ) * ((((S0_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FP3_sc : ℝ) * (S0_FP3_den : ℝ) *
          ((((S0_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FP4_den : ℤ := 18446744073709551616
private def S0_FP4_W : ℤ := 4398046511104
private def S0_FP4_sc : ℤ := 150150000
private def S0_FP4_dk : List ℤ := [37134354998751371264, 139995162134315008]
private def S0_FP4_M0 : List ℤ := [2279413880443355, -9449855710249488]
private def S0_FP4_M1 : List ℤ := [-9449855710249488, 39421292889829360]
private def S0_FP4_B0 : List ℤ := [16384]
private def S0_FP4_B1 : List ℤ := [-68311, 16384]
private def S0_FP4_Ms : List (List ℤ) := [S0_FP4_M0, S0_FP4_M1]
private def S0_FP4_Bs : List (List ℤ) := [S0_FP4_B0, S0_FP4_B1]
private def S0_FP4_MList : List Mon4 := matToM S0_FP4_Ms

private theorem S0_FP4_meta_ok :
    (decide (0 < S0_FP4_den) && decide (0 < S0_FP4_W) &&
      (S0_FP4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FP4_Ms.length = 2) && decide (S0_FP4_Bs.length = 2) &&
      sqMatOK 2 S0_FP4_Ms && symMat 2 S0_FP4_Ms &&
      rowBatchOK S0_FP4_W S0_FP4_Bs S0_FP4_dk 0 S0_FP4_Ms S0_FP4_Bs) = true := by decide +kernel

private lemma S0_FP4_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S0_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP4_den : ℝ) * w a * w b :=
  fBlock_psd S0_FP4_meta_ok w

noncomputable def S0_FP4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S0_FP4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FP4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FP4_sym (a b : ℝ) :
    S0_FP4_val a b = S0_FP4_val b a := by
  have hm := S0_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FP4_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S0_FP4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S0_FP4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FP4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FP4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FP4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FP4_evalM (u v t : ℝ) :
    (S0_FP4_sc : ℝ) * evalM u v t S0_FP4_MList =
      (S0_Cbase : ℝ) * S0_FP4_val u v := by
  have hm := S0_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FP4_MList]
  rw [evalM_matToM u v t S0_FP4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FP4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FP4_sc : ℝ) * (S0_FP4_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FP4_sc S0_FP4_den S0_Cbase; norm_num
  dsimp [S0_FP4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FP4_sc : ℝ) * ((((S0_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FP4_sc : ℝ) * (S0_FP4_den : ℝ) *
          ((((S0_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FP5_den : ℤ := 9223372036854775808
private def S0_FP5_W : ℤ := 4398046511104
private def S0_FP5_sc : ℤ := 300300000
private def S0_FP5_dk : List ℤ := [3790652074535440]
private def S0_FP5_M0 : List ℤ := [6687723467457]
private def S0_FP5_B0 : List ℤ := [16384]
private def S0_FP5_Ms : List (List ℤ) := [S0_FP5_M0]
private def S0_FP5_Bs : List (List ℤ) := [S0_FP5_B0]
private def S0_FP5_MList : List Mon4 := matToM S0_FP5_Ms

private theorem S0_FP5_meta_ok :
    (decide (0 < S0_FP5_den) && decide (0 < S0_FP5_W) &&
      (S0_FP5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FP5_Ms.length = 1) && decide (S0_FP5_Bs.length = 1) &&
      sqMatOK 1 S0_FP5_Ms && symMat 1 S0_FP5_Ms &&
      rowBatchOK S0_FP5_W S0_FP5_Bs S0_FP5_dk 0 S0_FP5_Ms S0_FP5_Bs) = true := by decide +kernel

private lemma S0_FP5_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S0_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP5_den : ℝ) * w a * w b :=
  fBlock_psd S0_FP5_meta_ok w

noncomputable def S0_FP5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S0_FP5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FP5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FP5_sym (a b : ℝ) :
    S0_FP5_val a b = S0_FP5_val b a := by
  have hm := S0_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FP5_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S0_FP5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S0_FP5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FP5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FP5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FP5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FP5_evalM (u v t : ℝ) :
    (S0_FP5_sc : ℝ) * evalM u v t S0_FP5_MList =
      (S0_Cbase : ℝ) * S0_FP5_val u v := by
  have hm := S0_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FP5_MList]
  rw [evalM_matToM u v t S0_FP5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FP5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FP5_sc : ℝ) * (S0_FP5_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FP5_sc S0_FP5_den S0_Cbase; norm_num
  dsimp [S0_FP5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FP5_sc : ℝ) * ((((S0_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FP5_sc : ℝ) * (S0_FP5_den : ℝ) *
          ((((S0_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FP5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FR0_den : ℤ := 9223372036854775808
private def S0_FR0_W : ℤ := 18014398509481984
private def S0_FR0_sc : ℤ := 300300000
private def S0_FR0_dk : List ℤ := [3569494899587548708864, 84925562345441256800256, 74480315560657682432, 500082866185568256, 443329221465473024, 134050835771424768]
private def S0_FR0_M0 : List ℤ := [13622998793544804, 54628717507008760, 79214956752479312, -5785826497385931, -136396282722536912, -114821723643292496]
private def S0_FR0_M1 : List ℤ := [54628717507008760, 543138768365042688, 23011489902828788, 63778703422718472, -216495936176535776, -144224012649947008]
private def S0_FR0_M2 : List ℤ := [79214956752479312, 23011489902828788, 729377130150280704, -112802492827089136, -1094756897521617280, -956247648842918528]
private def S0_FR0_M3 : List ℤ := [-5785826497385931, 63778703422718472, -112802492827089136, 25826426230456900, 146745125456299904, 133740964381015312]
private def S0_FR0_M4 : List ℤ := [-136396282722536912, -216495936176535776, -1094756897521617280, 146745125456299904, 1704269731477361152, 1473568138512414720]
private def S0_FR0_M5 : List ℤ := [-114821723643292496, -144224012649947008, -956247648842918528, 133740964381015312, 1473568138512414720, 1277694461898582272]
private def S0_FR0_B0 : List ℤ := [262144]
private def S0_FR0_B1 : List ℤ := [1051705, 262144]
private def S0_FR0_B2 : List ℤ := [1525037, -238539, 262144]
private def S0_FR0_B3 : List ℤ := [-111388, 70391, 13707, 262144]
private def S0_FR0_B4 : List ℤ := [-2625884, 267608, -300975, 229189, 262144]
private def S0_FR0_B5 : List ℤ := [-2210534, 256050, -300574, 36014, 188923, 262144]
private def S0_FR0_Ms : List (List ℤ) := [S0_FR0_M0, S0_FR0_M1, S0_FR0_M2, S0_FR0_M3, S0_FR0_M4, S0_FR0_M5]
private def S0_FR0_Bs : List (List ℤ) := [S0_FR0_B0, S0_FR0_B1, S0_FR0_B2, S0_FR0_B3, S0_FR0_B4, S0_FR0_B5]
private def S0_FR0_MList : List Mon4 := matToM S0_FR0_Ms

private theorem S0_FR0_meta_ok :
    (decide (0 < S0_FR0_den) && decide (0 < S0_FR0_W) &&
      (S0_FR0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FR0_Ms.length = 6) && decide (S0_FR0_Bs.length = 6) &&
      sqMatOK 6 S0_FR0_Ms && symMat 6 S0_FR0_Ms &&
      rowBatchOK S0_FR0_W S0_FR0_Bs S0_FR0_dk 0 S0_FR0_Ms S0_FR0_Bs) = true := by decide +kernel

private lemma S0_FR0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S0_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR0_den : ℝ) * w a * w b :=
  fBlock_psd S0_FR0_meta_ok w

noncomputable def S0_FR0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S0_FR0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FR0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FR0_sym (a b : ℝ) :
    S0_FR0_val a b = S0_FR0_val b a := by
  have hm := S0_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FR0_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S0_FR0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S0_FR0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FR0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FR0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FR0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FR0_evalM (u v t : ℝ) :
    (S0_FR0_sc : ℝ) * evalM u v t S0_FR0_MList =
      (S0_Cbase : ℝ) * S0_FR0_val u v := by
  have hm := S0_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FR0_MList]
  rw [evalM_matToM u v t S0_FR0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FR0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FR0_sc : ℝ) * (S0_FR0_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FR0_sc S0_FR0_den S0_Cbase; norm_num
  dsimp [S0_FR0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FR0_sc : ℝ) * ((((S0_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FR0_sc : ℝ) * (S0_FR0_den : ℝ) *
          ((((S0_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FR1_den : ℤ := 576460752303423488
private def S0_FR1_W : ℤ := 18014398509481984
private def S0_FR1_sc : ℤ := 4804800000
private def S0_FR1_dk : List ℤ := [6009461340978608603136, 5805774227345977114624, 3641043655986330468352, 83687559458193408, 15382512029138944]
private def S0_FR1_M0 : List ℤ := [22924679267836856, -12025513160293632, -5774672158608279, 8027695700711588, 6834525958743666]
private def S0_FR1_M1 : List ℤ := [-12025513160293632, 28455964039599856, 23424358547606744, -17685980128362404, -31174344629058060]
private def S0_FR1_M2 : List ℤ := [-5774672158608279, 23424358547606744, 34126098745062472, 13266165598751770, -7253662208585764]
private def S0_FR1_M3 : List ℤ := [8027695700711588, -17685980128362404, 13266165598751770, 66241438772532584, 58811193767104168]
private def S0_FR1_M4 : List ℤ := [6834525958743666, -31174344629058060, -7253662208585764, 58811193767104168, 64844717455480008]
private def S0_FR1_B0 : List ℤ := [262144]
private def S0_FR1_B1 : List ℤ := [-137514, 262144]
private def S0_FR1_B2 : List ℤ := [-66035, 241405, 262144]
private def S0_FR1_B3 : List ℤ := [91798, -159494, 522744, 262144]
private def S0_FR1_B4 : List ℤ := [78154, -326556, 375101, 277654, 262144]
private def S0_FR1_Ms : List (List ℤ) := [S0_FR1_M0, S0_FR1_M1, S0_FR1_M2, S0_FR1_M3, S0_FR1_M4]
private def S0_FR1_Bs : List (List ℤ) := [S0_FR1_B0, S0_FR1_B1, S0_FR1_B2, S0_FR1_B3, S0_FR1_B4]
private def S0_FR1_MList : List Mon4 := matToM S0_FR1_Ms

private theorem S0_FR1_meta_ok :
    (decide (0 < S0_FR1_den) && decide (0 < S0_FR1_W) &&
      (S0_FR1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FR1_Ms.length = 5) && decide (S0_FR1_Bs.length = 5) &&
      sqMatOK 5 S0_FR1_Ms && symMat 5 S0_FR1_Ms &&
      rowBatchOK S0_FR1_W S0_FR1_Bs S0_FR1_dk 0 S0_FR1_Ms S0_FR1_Bs) = true := by decide +kernel

private lemma S0_FR1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S0_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR1_den : ℝ) * w a * w b :=
  fBlock_psd S0_FR1_meta_ok w

noncomputable def S0_FR1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S0_FR1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FR1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FR1_sym (a b : ℝ) :
    S0_FR1_val a b = S0_FR1_val b a := by
  have hm := S0_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FR1_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S0_FR1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S0_FR1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FR1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FR1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FR1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FR1_evalM (u v t : ℝ) :
    (S0_FR1_sc : ℝ) * evalM u v t S0_FR1_MList =
      (S0_Cbase : ℝ) * S0_FR1_val u v := by
  have hm := S0_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FR1_MList]
  rw [evalM_matToM u v t S0_FR1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FR1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FR1_sc : ℝ) * (S0_FR1_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FR1_sc S0_FR1_den S0_Cbase; norm_num
  dsimp [S0_FR1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FR1_sc : ℝ) * ((((S0_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FR1_sc : ℝ) * (S0_FR1_den : ℝ) *
          ((((S0_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FR2_den : ℤ := 2305843009213693952
private def S0_FR2_W : ℤ := 4398046511104
private def S0_FR2_sc : ℤ := 1201200000
private def S0_FR2_dk : List ℤ := [540722731853521944576, 1298237172023296, 3884268359974912, 4014998235455488]
private def S0_FR2_M0 : List ℤ := [33004710516713012, -12270736241095762, -18093114669124784, 10998841345763112]
private def S0_FR2_M1 : List ℤ := [-12270736241095762, 4564021842855710, 6727085931399484, -4089527597128417]
private def S0_FR2_M2 : List ℤ := [-18093114669124784, 6727085931399484, 9920960563521418, -6029512811069499]
private def S0_FR2_M3 : List ℤ := [10998841345763112, -4089527597128417, -6029512811069499, 3667860633039132]
private def S0_FR2_B0 : List ℤ := [16384]
private def S0_FR2_B1 : List ℤ := [-6092, 16384]
private def S0_FR2_B2 : List ℤ := [-8982, -7344, 16384]
private def S0_FR2_B3 : List ℤ := [5460, -20002, 19420, 16384]
private def S0_FR2_Ms : List (List ℤ) := [S0_FR2_M0, S0_FR2_M1, S0_FR2_M2, S0_FR2_M3]
private def S0_FR2_Bs : List (List ℤ) := [S0_FR2_B0, S0_FR2_B1, S0_FR2_B2, S0_FR2_B3]
private def S0_FR2_MList : List Mon4 := matToM S0_FR2_Ms

private theorem S0_FR2_meta_ok :
    (decide (0 < S0_FR2_den) && decide (0 < S0_FR2_W) &&
      (S0_FR2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FR2_Ms.length = 4) && decide (S0_FR2_Bs.length = 4) &&
      sqMatOK 4 S0_FR2_Ms && symMat 4 S0_FR2_Ms &&
      rowBatchOK S0_FR2_W S0_FR2_Bs S0_FR2_dk 0 S0_FR2_Ms S0_FR2_Bs) = true := by decide +kernel

private lemma S0_FR2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S0_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR2_den : ℝ) * w a * w b :=
  fBlock_psd S0_FR2_meta_ok w

noncomputable def S0_FR2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S0_FR2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FR2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FR2_sym (a b : ℝ) :
    S0_FR2_val a b = S0_FR2_val b a := by
  have hm := S0_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FR2_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S0_FR2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S0_FR2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FR2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FR2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FR2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FR2_evalM (u v t : ℝ) :
    (S0_FR2_sc : ℝ) * evalM u v t S0_FR2_MList =
      (S0_Cbase : ℝ) * S0_FR2_val u v := by
  have hm := S0_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FR2_MList]
  rw [evalM_matToM u v t S0_FR2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FR2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FR2_sc : ℝ) * (S0_FR2_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FR2_sc S0_FR2_den S0_Cbase; norm_num
  dsimp [S0_FR2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FR2_sc : ℝ) * ((((S0_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FR2_sc : ℝ) * (S0_FR2_den : ℝ) *
          ((((S0_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FR3_den : ℤ := 9223372036854775808
private def S0_FR3_W : ℤ := 4398046511104
private def S0_FR3_sc : ℤ := 300300000
private def S0_FR3_dk : List ℤ := [354237144739211509760, 4294102539653120, 19789579709579264]
private def S0_FR3_M0 : List ℤ := [21627375839137440, -6511248238799579, 40012535975847496]
private def S0_FR3_M1 : List ℤ := [-6511248238799579, 1967613485226734, -12050060982207570]
private def S0_FR3_M2 : List ℤ := [40012535975847496, -12050060982207570, 74056487015963312]
private def S0_FR3_B0 : List ℤ := [16384]
private def S0_FR3_B1 : List ℤ := [-4934, 16384]
private def S0_FR3_B2 : List ℤ := [30321, -5331, 16384]
private def S0_FR3_Ms : List (List ℤ) := [S0_FR3_M0, S0_FR3_M1, S0_FR3_M2]
private def S0_FR3_Bs : List (List ℤ) := [S0_FR3_B0, S0_FR3_B1, S0_FR3_B2]
private def S0_FR3_MList : List Mon4 := matToM S0_FR3_Ms

private theorem S0_FR3_meta_ok :
    (decide (0 < S0_FR3_den) && decide (0 < S0_FR3_W) &&
      (S0_FR3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FR3_Ms.length = 3) && decide (S0_FR3_Bs.length = 3) &&
      sqMatOK 3 S0_FR3_Ms && symMat 3 S0_FR3_Ms &&
      rowBatchOK S0_FR3_W S0_FR3_Bs S0_FR3_dk 0 S0_FR3_Ms S0_FR3_Bs) = true := by decide +kernel

private lemma S0_FR3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S0_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR3_den : ℝ) * w a * w b :=
  fBlock_psd S0_FR3_meta_ok w

noncomputable def S0_FR3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S0_FR3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FR3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FR3_sym (a b : ℝ) :
    S0_FR3_val a b = S0_FR3_val b a := by
  have hm := S0_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FR3_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S0_FR3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S0_FR3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FR3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FR3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FR3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FR3_evalM (u v t : ℝ) :
    (S0_FR3_sc : ℝ) * evalM u v t S0_FR3_MList =
      (S0_Cbase : ℝ) * S0_FR3_val u v := by
  have hm := S0_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FR3_MList]
  rw [evalM_matToM u v t S0_FR3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FR3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FR3_sc : ℝ) * (S0_FR3_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FR3_sc S0_FR3_den S0_Cbase; norm_num
  dsimp [S0_FR3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FR3_sc : ℝ) * ((((S0_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FR3_sc : ℝ) * (S0_FR3_den : ℝ) *
          ((((S0_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FR4_den : ℤ := 18446744073709551616
private def S0_FR4_W : ℤ := 4398046511104
private def S0_FR4_sc : ℤ := 150150000
private def S0_FR4_dk : List ℤ := [7582457177936928, 7699286977528237]
private def S0_FR4_M0 : List ℤ := [13375517310211, -759445484]
private def S0_FR4_M1 : List ℤ := [-759445484, 13382649281528]
private def S0_FR4_B0 : List ℤ := [16384]
private def S0_FR4_B1 : List ℤ := [-27, 16384]
private def S0_FR4_Ms : List (List ℤ) := [S0_FR4_M0, S0_FR4_M1]
private def S0_FR4_Bs : List (List ℤ) := [S0_FR4_B0, S0_FR4_B1]
private def S0_FR4_MList : List Mon4 := matToM S0_FR4_Ms

private theorem S0_FR4_meta_ok :
    (decide (0 < S0_FR4_den) && decide (0 < S0_FR4_W) &&
      (S0_FR4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FR4_Ms.length = 2) && decide (S0_FR4_Bs.length = 2) &&
      sqMatOK 2 S0_FR4_Ms && symMat 2 S0_FR4_Ms &&
      rowBatchOK S0_FR4_W S0_FR4_Bs S0_FR4_dk 0 S0_FR4_Ms S0_FR4_Bs) = true := by decide +kernel

private lemma S0_FR4_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S0_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR4_den : ℝ) * w a * w b :=
  fBlock_psd S0_FR4_meta_ok w

noncomputable def S0_FR4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S0_FR4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FR4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FR4_sym (a b : ℝ) :
    S0_FR4_val a b = S0_FR4_val b a := by
  have hm := S0_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FR4_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S0_FR4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S0_FR4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FR4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FR4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FR4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FR4_evalM (u v t : ℝ) :
    (S0_FR4_sc : ℝ) * evalM u v t S0_FR4_MList =
      (S0_Cbase : ℝ) * S0_FR4_val u v := by
  have hm := S0_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FR4_MList]
  rw [evalM_matToM u v t S0_FR4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FR4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FR4_sc : ℝ) * (S0_FR4_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FR4_sc S0_FR4_den S0_Cbase; norm_num
  dsimp [S0_FR4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FR4_sc : ℝ) * ((((S0_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FR4_sc : ℝ) * (S0_FR4_den : ℝ) *
          ((((S0_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_FR5_den : ℤ := 18446744073709551616
private def S0_FR5_W : ℤ := 4398046511104
private def S0_FR5_sc : ℤ := 150150000
private def S0_FR5_dk : List ℤ := [7583264177034272]
private def S0_FR5_M0 : List ℤ := [13375566565527]
private def S0_FR5_B0 : List ℤ := [16384]
private def S0_FR5_Ms : List (List ℤ) := [S0_FR5_M0]
private def S0_FR5_Bs : List (List ℤ) := [S0_FR5_B0]
private def S0_FR5_MList : List Mon4 := matToM S0_FR5_Ms

private theorem S0_FR5_meta_ok :
    (decide (0 < S0_FR5_den) && decide (0 < S0_FR5_W) &&
      (S0_FR5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S0_FR5_Ms.length = 1) && decide (S0_FR5_Bs.length = 1) &&
      sqMatOK 1 S0_FR5_Ms && symMat 1 S0_FR5_Ms &&
      rowBatchOK S0_FR5_W S0_FR5_Bs S0_FR5_dk 0 S0_FR5_Ms S0_FR5_Bs) = true := by decide +kernel

private lemma S0_FR5_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S0_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR5_den : ℝ) * w a * w b :=
  fBlock_psd S0_FR5_meta_ok w

noncomputable def S0_FR5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S0_FR5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S0_FR5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S0_FR5_sym (a b : ℝ) :
    S0_FR5_val a b = S0_FR5_val b a := by
  have hm := S0_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S0_FR5_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S0_FR5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S0_FR5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S0_FR5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S0_FR5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S0_FR5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S0_FR5_evalM (u v t : ℝ) :
    (S0_FR5_sc : ℝ) * evalM u v t S0_FR5_MList =
      (S0_Cbase : ℝ) * S0_FR5_val u v := by
  have hm := S0_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S0_FR5_MList]
  rw [evalM_matToM u v t S0_FR5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S0_FR5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S0_FR5_sc : ℝ) * (S0_FR5_den : ℝ) = (S0_Cbase : ℝ) := by
    unfold S0_FR5_sc S0_FR5_den S0_Cbase; norm_num
  dsimp [S0_FR5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S0_FR5_sc : ℝ) * ((((S0_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S0_FR5_sc : ℝ) * (S0_FR5_den : ℝ) *
          ((((S0_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S0_FR5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S0_P_base_0 : List Mon4 := [⟨0, 0, 0, -95570025519381523860750000⟩, ⟨0, 0, 1, 46615679364605298047100000⟩, ⟨0, 0, 2, 195362451909616536745200000⟩, ⟨0, 0, 3, 108815517930037882563600000⟩, ⟨0, 0, 4, 2738031953188558026000000⟩, ⟨0, 0, 5, 32133173716437393600000⟩, ⟨0, 1, 0, 15420397779697954243200000⟩, ⟨0, 1, 1, -34978033559785627911600000⟩, ⟨0, 1, 2, -1520720950600459608000000⟩, ⟨0, 1, 3, -28172195447743865918400000⟩, ⟨0, 1, 4, -11351166679151684985600000⟩, ⟨0, 2, 0, 135318183319820366365500000⟩]
private def S0_P_base_1 : List Mon4 := [⟨0, 2, 1, -10545255886693763235000000⟩, ⟨0, 2, 2, -77483864707020179007600000⟩, ⟨0, 2, 3, -49757657937165591613200000⟩, ⟨0, 3, 0, -58652853618612822168600000⟩, ⟨0, 3, 1, -8990351447295332914800000⟩, ⟨0, 3, 2, -632295574339568739600000⟩, ⟨0, 4, 0, -47207324845398298731150000⟩, ⟨0, 4, 1, 11457184680039448650300000⟩, ⟨0, 5, 0, 1229607503153347117800000⟩, ⟨1, 0, 0, 15420397779697954243200000⟩, ⟨1, 0, 1, -34978033559785627911600000⟩, ⟨1, 0, 2, -1520720950600459608000000⟩]
private def S0_P_base_2 : List Mon4 := [⟨1, 0, 3, -28172195447743865918400000⟩, ⟨1, 0, 4, -11351166679151684985600000⟩, ⟨1, 1, 0, 149546005770403033291500000⟩, ⟨1, 1, 1, -111082789554446831121000000⟩, ⟨1, 1, 2, -372736831293815562974400000⟩, ⟨1, 1, 3, 1721311327953658240800000⟩, ⟨1, 1, 4, 47192191150680840264000000⟩, ⟨1, 2, 0, 6279818896189098460200000⟩, ⟨1, 2, 1, 25957320987105167259600000⟩, ⟨1, 2, 2, 69815149465312499648400000⟩, ⟨1, 2, 3, 116260119086495848464000000⟩, ⟨1, 3, 0, -201023241744198003530400000⟩]
private def S0_P_base_3 : List Mon4 := [⟨1, 3, 1, -158703229924687643995800000⟩, ⟨1, 3, 2, 179464056768543662715600000⟩, ⟨1, 4, 0, -6344776065001517543400000⟩, ⟨1, 4, 1, -339471746860010321356800000⟩, ⟨1, 5, 0, 177209077560986272101300000⟩, ⟨2, 0, 0, 135318183319820366365500000⟩, ⟨2, 0, 1, -10545255886693763235000000⟩, ⟨2, 0, 2, -77483864707020179007600000⟩, ⟨2, 0, 3, -49757657937165591613200000⟩, ⟨2, 1, 0, 6279818896189098460200000⟩, ⟨2, 1, 1, 25957320987105167259600000⟩, ⟨2, 1, 2, 69815149465312499648400000⟩]
private def S0_P_base_4 : List Mon4 := [⟨2, 1, 3, 116260119086495848464000000⟩, ⟨2, 2, 0, -438569766744855817671600000⟩, ⟨2, 2, 1, 320655220609842700982400000⟩, ⟨2, 2, 2, 338213404356949101380400000⟩, ⟨2, 2, 3, 458939875930658429907600000⟩, ⟨2, 3, 0, -280489599834015665293200000⟩, ⟨2, 3, 1, 702327365929585420424400000⟩, ⟨2, 3, 2, 360974621704725082454400000⟩, ⟨2, 4, 0, 463078445674270024899300000⟩, ⟨2, 4, 1, 757618516195981344504600000⟩, ⟨2, 5, 0, 634563981744898665259800000⟩, ⟨3, 0, 0, -58652853618612822168600000⟩]
private def S0_P_base_5 : List Mon4 := [⟨3, 0, 1, -8990351447295332914800000⟩, ⟨3, 0, 2, -632295574339568739600000⟩, ⟨3, 1, 0, -201023241744198003530400000⟩, ⟨3, 1, 1, -158703229924687643995800000⟩, ⟨3, 1, 2, 179464056768543662715600000⟩, ⟨3, 2, 0, -280489599834015665293200000⟩, ⟨3, 2, 1, 702327365929585420424400000⟩, ⟨3, 2, 2, 360974621704725082454400000⟩, ⟨3, 3, 0, 138780361641246529003800000⟩, ⟨3, 3, 1, 1041508337238531808846200000⟩, ⟨3, 3, 2, -486755807478666688762800000⟩, ⟨3, 4, 0, -309941628138081866526600000⟩]
private def S0_P_base_6 : List Mon4 := [⟨3, 4, 1, 379723306391453380356000000⟩, ⟨3, 5, 0, -293581196838351484662600000⟩, ⟨4, 0, 0, -47207324845398298731150000⟩, ⟨4, 0, 1, 11457184680039448650300000⟩, ⟨4, 1, 0, -6344776065001517543400000⟩, ⟨4, 1, 1, -339471746860010321356800000⟩, ⟨4, 2, 0, 463078445674270024899300000⟩, ⟨4, 2, 1, 757618516195981344504600000⟩, ⟨4, 3, 0, -309941628138081866526600000⟩, ⟨4, 3, 1, 379723306391453380356000000⟩, ⟨4, 4, 0, -1546472042097493750989750000⟩, ⟨4, 4, 1, 208687814259195722150700000⟩]
private def S0_P_base_7 : List Mon4 := [⟨4, 5, 0, -1139796232658053250280000000⟩, ⟨5, 0, 0, 1229607503153347117800000⟩, ⟨5, 1, 0, 177209077560986272101300000⟩, ⟨5, 2, 0, 634563981744898665259800000⟩, ⟨5, 3, 0, -293581196838351484662600000⟩, ⟨5, 4, 0, -1139796232658053250280000000⟩, ⟨5, 5, 0, -573447179176749134357100000⟩]
def S0_P_base_qs : List (List Mon4) := [S0_P_base_0, S0_P_base_1, S0_P_base_2, S0_P_base_3, S0_P_base_4, S0_P_base_5, S0_P_base_6, S0_P_base_7]
private def S0_R_base_0 : List Mon4 := [⟨0, 0, 0, -35552263401050037191550000⟩, ⟨0, 0, 1, 90674437759222675408050000⟩, ⟨0, 0, 2, 79274449873958314575600000⟩, ⟨0, 0, 3, 25938637031575615347000000⟩, ⟨0, 0, 4, 16066671393025453200000⟩, ⟨0, 0, 5, 32133461117022064800000⟩, ⟨0, 1, 0, 31144612126128220519800000⟩, ⟨0, 1, 1, -51914202094244302312500000⟩, ⟨0, 1, 2, -29479215833362543248000000⟩, ⟨0, 1, 3, -7821311384446054294800000⟩, ⟨0, 1, 4, -912245915380800000⟩, ⟨0, 2, 0, 85162942458149641585500000⟩]
private def S0_R_base_1 : List Mon4 := [⟨0, 2, 1, -44329418968041287180100000⟩, ⟨0, 2, 2, -43450832009712355628400000⟩, ⟨0, 2, 3, 48103225040584289776200000⟩, ⟨0, 3, 0, -29688900066438395682900000⟩, ⟨0, 3, 1, 32705488764444497301300000⟩, ⟨0, 3, 2, 26423615536815384888000000⟩, ⟨0, 4, 0, -62691244708206397032750000⟩, ⟨0, 4, 1, 68895865693811644938450000⟩, ⟨0, 5, 0, -21269155499580825837000000⟩, ⟨1, 0, 0, 31144612126128220519800000⟩, ⟨1, 0, 1, -51914202094244302312500000⟩, ⟨1, 0, 2, -29479215833362543248000000⟩]
private def S0_R_base_2 : List Mon4 := [⟨1, 0, 3, -7821311384446054294800000⟩, ⟨1, 0, 4, -912245915380800000⟩, ⟨1, 1, 0, 66949840747950986375550000⟩, ⟨1, 1, 1, -23596306719288005703000000⟩, ⟨1, 1, 2, -66867380257767259770600000⟩, ⟨1, 1, 3, 2299230632882251068000000⟩, ⟨1, 1, 4, -144592067268138890400000⟩, ⟨1, 2, 0, 36004368746523976698900000⟩, ⟨1, 2, 1, 176497706016802229159100000⟩, ⟨1, 2, 2, 39625084482686367865200000⟩, ⟨1, 2, 3, -14474529602844071560800000⟩, ⟨1, 3, 0, 73872788383613334815700000⟩]
private def S0_R_base_3 : List Mon4 := [⟨1, 3, 1, 3696689687509797178200000⟩, ⟨1, 3, 2, -154118280982777206895800000⟩, ⟨1, 4, 0, -89638642891491870075900000⟩, ⟨1, 4, 1, -213489622086199736277000000⟩, ⟨1, 5, 0, -117116667837471764512050000⟩, ⟨2, 0, 0, 85162942458149641585500000⟩, ⟨2, 0, 1, -44329418968041287180100000⟩, ⟨2, 0, 2, -43450832009712355628400000⟩, ⟨2, 0, 3, 48103225040584289776200000⟩, ⟨2, 1, 0, 36004368746523976698900000⟩, ⟨2, 1, 1, 176497706016802229159100000⟩, ⟨2, 1, 2, 39625084482686367865200000⟩]
private def S0_R_base_4 : List Mon4 := [⟨2, 1, 3, -14474529602844071560800000⟩, ⟨2, 2, 0, 68332627582472520867600000⟩, ⟨2, 2, 1, 205821090772601867362800000⟩, ⟨2, 2, 2, 16823957059405923226800000⟩, ⟨2, 2, 3, 89173519035081187707000000⟩, ⟨2, 3, 0, -137618436228748889313900000⟩, ⟨2, 3, 1, 2965121256311672558100000⟩, ⟨2, 3, 2, 28938293616940257950400000⟩, ⟨2, 4, 0, -255354863501932749254700000⟩, ⟨2, 4, 1, 159724602742830865439700000⟩, ⟨2, 5, 0, -120549621183269936057400000⟩, ⟨3, 0, 0, -29688900066438395682900000⟩]
private def S0_R_base_5 : List Mon4 := [⟨3, 0, 1, 32705488764444497301300000⟩, ⟨3, 0, 2, 26423615536815384888000000⟩, ⟨3, 1, 0, 73872788383613334815700000⟩, ⟨3, 1, 1, 3696689687509797178200000⟩, ⟨3, 1, 2, -154118280982777206895800000⟩, ⟨3, 2, 0, -137618436228748889313900000⟩, ⟨3, 2, 1, 2965121256311672558100000⟩, ⟨3, 2, 2, 28938293616940257950400000⟩, ⟨3, 3, 0, -176841452459631723363600000⟩, ⟨3, 3, 1, 275894369322393093472200000⟩, ⟨3, 3, 2, -258178746166308711143400000⟩, ⟨3, 4, 0, -6024559361417388491700000⟩]
private def S0_R_base_6 : List Mon4 := [⟨3, 4, 1, 278978928974688266524200000⟩, ⟨3, 5, 0, -4232979264521033126100000⟩, ⟨4, 0, 0, -62691244708206397032750000⟩, ⟨4, 0, 1, 68895865693811644938450000⟩, ⟨4, 1, 0, -89638642891491870075900000⟩, ⟨4, 1, 1, -213489622086199736277000000⟩, ⟨4, 2, 0, -255354863501932749254700000⟩, ⟨4, 2, 1, 159724602742830865439700000⟩, ⟨4, 3, 0, -6024559361417388491700000⟩, ⟨4, 3, 1, 278978928974688266524200000⟩, ⟨4, 4, 0, 204843527181599461605450000⟩, ⟨4, 4, 1, 494113087174869368456250000⟩]
private def S0_R_base_7 : List Mon4 := [⟨4, 5, 0, 156312470593365545659200000⟩, ⟨5, 0, 0, -21269155499580825837000000⟩, ⟨5, 1, 0, -117116667837471764512050000⟩, ⟨5, 2, 0, -120549621183269936057400000⟩, ⟨5, 3, 0, -4232979264521033126100000⟩, ⟨5, 4, 0, 156312470593365545659200000⟩, ⟨5, 5, 0, 54292420683036544158150000⟩]
def S0_R_base_qs : List (List Mon4) := [S0_R_base_0, S0_R_base_1, S0_R_base_2, S0_R_base_3, S0_R_base_4, S0_R_base_5, S0_R_base_6, S0_R_base_7]

noncomputable def S0_P_fn (a b c : ℝ) : ℝ := S0_FP0_val a b * projectedPower a b c 0 + S0_FP1_val a b * projectedPower a b c 1 + S0_FP2_val a b * projectedPower a b c 2 + S0_FP3_val a b * projectedPower a b c 3 + S0_FP4_val a b * projectedPower a b c 4 + S0_FP5_val a b * projectedPower a b c 5

lemma S0_P_sym (a b c : ℝ) : S0_P_fn a b c = S0_P_fn b a c := by
  dsimp [S0_P_fn]
  rw [S0_FP0_sym a b, projectedPower_swapUV_0 a b c, S0_FP1_sym a b, projectedPower_swapUV_1 a b c, S0_FP2_sym a b, projectedPower_swapUV_2 a b c, S0_FP3_sym a b, projectedPower_swapUV_3 a b c, S0_FP4_sym a b, projectedPower_swapUV_4 a b c, S0_FP5_sym a b, projectedPower_swapUV_5 a b c]

lemma S0_P_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S0_P_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S0_P_fn, S0_FP0_val, S0_FP1_val, S0_FP2_val, S0_FP3_val, S0_FP4_val, S0_FP5_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S0_FP0_psd (n := 6) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S0_FP1_psd (n := 5) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S0_FP2_psd (n := 4) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S0_FP3_psd (n := 3) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S0_FP4_psd (n := 2) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S0_FP5_psd (n := 1) (k := 5)
  linarith only [h0, h1, h2, h3, h4, h5]

private def S0_P_raw_qs : List (List Mon4) := mulTermsByM S0_FP0_MList (scaleM S0_FP0_sc q0_r) ++ mulTermsByM S0_FP1_MList (scaleM S0_FP1_sc q1_r) ++ mulTermsByM S0_FP2_MList (scaleM S0_FP2_sc q2_r) ++ mulTermsByM S0_FP3_MList (scaleM S0_FP3_sc q3_r) ++ mulTermsByM S0_FP4_MList (scaleM S0_FP4_sc q4_r) ++ mulTermsByM S0_FP5_MList (scaleM S0_FP5_sc q5_r)

private theorem S0_P_raw_bounds :
    (S0_P_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S0_P_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S0_P_raw_qs.length ≤ 1024 ∧ S0_P_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S0_P_raw_qs) (toSTreeM S0_P_base_qs) = true := by decide +kernel

lemma S0_P_base_eq (u v t : ℝ) :
    evalMM u v t S0_P_base_qs = (S0_Cbase : ℝ) * S0_P_fn u v t := by
  have hb := S0_P_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S0_FP0_MList (scaleM S0_FP0_sc q0_r)) =
      (S0_Cbase : ℝ) * (S0_FP0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S0_FP0_evalM u v t
    calc ((S0_FP0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S0_FP0_MList
        = projectedPower u v t 0 * ((S0_FP0_sc : ℝ) * evalM u v t S0_FP0_MList) := by ring
      _ = projectedPower u v t 0 * ((S0_Cbase : ℝ) * S0_FP0_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FP0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S0_FP1_MList (scaleM S0_FP1_sc q1_r)) =
      (S0_Cbase : ℝ) * (S0_FP1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S0_FP1_evalM u v t
    calc ((S0_FP1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S0_FP1_MList
        = projectedPower u v t 1 * ((S0_FP1_sc : ℝ) * evalM u v t S0_FP1_MList) := by ring
      _ = projectedPower u v t 1 * ((S0_Cbase : ℝ) * S0_FP1_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FP1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S0_FP2_MList (scaleM S0_FP2_sc q2_r)) =
      (S0_Cbase : ℝ) * (S0_FP2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S0_FP2_evalM u v t
    calc ((S0_FP2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S0_FP2_MList
        = projectedPower u v t 2 * ((S0_FP2_sc : ℝ) * evalM u v t S0_FP2_MList) := by ring
      _ = projectedPower u v t 2 * ((S0_Cbase : ℝ) * S0_FP2_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FP2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S0_FP3_MList (scaleM S0_FP3_sc q3_r)) =
      (S0_Cbase : ℝ) * (S0_FP3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S0_FP3_evalM u v t
    calc ((S0_FP3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S0_FP3_MList
        = projectedPower u v t 3 * ((S0_FP3_sc : ℝ) * evalM u v t S0_FP3_MList) := by ring
      _ = projectedPower u v t 3 * ((S0_Cbase : ℝ) * S0_FP3_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FP3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S0_FP4_MList (scaleM S0_FP4_sc q4_r)) =
      (S0_Cbase : ℝ) * (S0_FP4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S0_FP4_evalM u v t
    calc ((S0_FP4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S0_FP4_MList
        = projectedPower u v t 4 * ((S0_FP4_sc : ℝ) * evalM u v t S0_FP4_MList) := by ring
      _ = projectedPower u v t 4 * ((S0_Cbase : ℝ) * S0_FP4_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FP4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S0_FP5_MList (scaleM S0_FP5_sc q5_r)) =
      (S0_Cbase : ℝ) * (S0_FP5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S0_FP5_evalM u v t
    calc ((S0_FP5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S0_FP5_MList
        = projectedPower u v t 5 * ((S0_FP5_sc : ℝ) * evalM u v t S0_FP5_MList) := by ring
      _ = projectedPower u v t 5 * ((S0_Cbase : ℝ) * S0_FP5_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FP5_val u v * projectedPower u v t 5) := by ring
  dsimp [S0_P_raw_qs, S0_P_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5]


noncomputable def S0_R_fn (a b c : ℝ) : ℝ := S0_FR0_val a b * projectedPower a b c 0 + S0_FR1_val a b * projectedPower a b c 1 + S0_FR2_val a b * projectedPower a b c 2 + S0_FR3_val a b * projectedPower a b c 3 + S0_FR4_val a b * projectedPower a b c 4 + S0_FR5_val a b * projectedPower a b c 5

lemma S0_R_sym (a b c : ℝ) : S0_R_fn a b c = S0_R_fn b a c := by
  dsimp [S0_R_fn]
  rw [S0_FR0_sym a b, projectedPower_swapUV_0 a b c, S0_FR1_sym a b, projectedPower_swapUV_1 a b c, S0_FR2_sym a b, projectedPower_swapUV_2 a b c, S0_FR3_sym a b, projectedPower_swapUV_3 a b c, S0_FR4_sym a b, projectedPower_swapUV_4 a b c, S0_FR5_sym a b, projectedPower_swapUV_5 a b c]

lemma S0_R_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S0_R_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S0_R_fn, S0_FR0_val, S0_FR1_val, S0_FR2_val, S0_FR3_val, S0_FR4_val, S0_FR5_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S0_FR0_psd (n := 6) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S0_FR1_psd (n := 5) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S0_FR2_psd (n := 4) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S0_FR3_psd (n := 3) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S0_FR4_psd (n := 2) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S0_FR5_psd (n := 1) (k := 5)
  linarith only [h0, h1, h2, h3, h4, h5]

private def S0_R_raw_qs : List (List Mon4) := mulTermsByM S0_FR0_MList (scaleM S0_FR0_sc q0_r) ++ mulTermsByM S0_FR1_MList (scaleM S0_FR1_sc q1_r) ++ mulTermsByM S0_FR2_MList (scaleM S0_FR2_sc q2_r) ++ mulTermsByM S0_FR3_MList (scaleM S0_FR3_sc q3_r) ++ mulTermsByM S0_FR4_MList (scaleM S0_FR4_sc q4_r) ++ mulTermsByM S0_FR5_MList (scaleM S0_FR5_sc q5_r)

private theorem S0_R_raw_bounds :
    (S0_R_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S0_R_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S0_R_raw_qs.length ≤ 1024 ∧ S0_R_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S0_R_raw_qs) (toSTreeM S0_R_base_qs) = true := by decide +kernel

lemma S0_R_base_eq (u v t : ℝ) :
    evalMM u v t S0_R_base_qs = (S0_Cbase : ℝ) * S0_R_fn u v t := by
  have hb := S0_R_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S0_FR0_MList (scaleM S0_FR0_sc q0_r)) =
      (S0_Cbase : ℝ) * (S0_FR0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S0_FR0_evalM u v t
    calc ((S0_FR0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S0_FR0_MList
        = projectedPower u v t 0 * ((S0_FR0_sc : ℝ) * evalM u v t S0_FR0_MList) := by ring
      _ = projectedPower u v t 0 * ((S0_Cbase : ℝ) * S0_FR0_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FR0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S0_FR1_MList (scaleM S0_FR1_sc q1_r)) =
      (S0_Cbase : ℝ) * (S0_FR1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S0_FR1_evalM u v t
    calc ((S0_FR1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S0_FR1_MList
        = projectedPower u v t 1 * ((S0_FR1_sc : ℝ) * evalM u v t S0_FR1_MList) := by ring
      _ = projectedPower u v t 1 * ((S0_Cbase : ℝ) * S0_FR1_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FR1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S0_FR2_MList (scaleM S0_FR2_sc q2_r)) =
      (S0_Cbase : ℝ) * (S0_FR2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S0_FR2_evalM u v t
    calc ((S0_FR2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S0_FR2_MList
        = projectedPower u v t 2 * ((S0_FR2_sc : ℝ) * evalM u v t S0_FR2_MList) := by ring
      _ = projectedPower u v t 2 * ((S0_Cbase : ℝ) * S0_FR2_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FR2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S0_FR3_MList (scaleM S0_FR3_sc q3_r)) =
      (S0_Cbase : ℝ) * (S0_FR3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S0_FR3_evalM u v t
    calc ((S0_FR3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S0_FR3_MList
        = projectedPower u v t 3 * ((S0_FR3_sc : ℝ) * evalM u v t S0_FR3_MList) := by ring
      _ = projectedPower u v t 3 * ((S0_Cbase : ℝ) * S0_FR3_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FR3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S0_FR4_MList (scaleM S0_FR4_sc q4_r)) =
      (S0_Cbase : ℝ) * (S0_FR4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S0_FR4_evalM u v t
    calc ((S0_FR4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S0_FR4_MList
        = projectedPower u v t 4 * ((S0_FR4_sc : ℝ) * evalM u v t S0_FR4_MList) := by ring
      _ = projectedPower u v t 4 * ((S0_Cbase : ℝ) * S0_FR4_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FR4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S0_FR5_MList (scaleM S0_FR5_sc q5_r)) =
      (S0_Cbase : ℝ) * (S0_FR5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S0_FR5_evalM u v t
    calc ((S0_FR5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S0_FR5_MList
        = projectedPower u v t 5 * ((S0_FR5_sc : ℝ) * evalM u v t S0_FR5_MList) := by ring
      _ = projectedPower u v t 5 * ((S0_Cbase : ℝ) * S0_FR5_val u v) := by rw [hm]
      _ = (S0_Cbase : ℝ) * (S0_FR5_val u v * projectedPower u v t 5) := by ring
  dsimp [S0_R_raw_qs, S0_R_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5]

end Sphere.Work.M604
