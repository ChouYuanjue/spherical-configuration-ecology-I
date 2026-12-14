import SphereWork.M604.QPolys
import SphereWork.M604.Helpers

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S1_Ctot : ℤ := 41546679340012337627136000000
def S1_Cbase : ℤ := 692444655666872293785600000
lemma S1_Ctot_pos : (0 : ℝ) < (S1_Ctot : ℝ) := by unfold S1_Ctot; norm_num
lemma S1_Cbase_pos : (0 : ℝ) < (S1_Cbase : ℝ) := by unfold S1_Cbase; norm_num
lemma S1_Ctot_eq : (S1_Ctot : ℝ) = 60 * (S1_Cbase : ℝ) := by
  unfold S1_Ctot S1_Cbase; norm_num

private def S1_FP0_den : ℤ := 2305843009213693952
private def S1_FP0_W : ℤ := 18014398509481984
private def S1_FP0_sc : ℤ := 300300000
private def S1_FP0_dk : List ℤ := [1786777177477445582848, 44178997918477529907200, 540045188243914752, 7748675078937640960, 977201154091909120, 1024903300274716672]
private def S1_FP0_M0 : List ℤ := [6817628103310817, 9380007580948720, 7384991280020680, -45638143150873656, -29893282399794172, -48505997115108496]
private def S1_FP0_M1 : List ℤ := [9380007580948720, 181439620363907136, -17617635029733002, -159058852549095104, -16411824358319312, 77680181363237808]
private def S1_FP0_M2 : List ℤ := [7384991280020680, -17617635029733002, 12584543079508042, -33585139378514492, -36468680590819776, -76371622525058304]
private def S1_FP0_M3 : List ℤ := [-45638143150873656, -159058852549095104, -33585139378514492, 360591701883188736, 186050373007979424, 242322096259854624]
private def S1_FP0_M4 : List ℤ := [-29893282399794172, -16411824358319312, -36468680590819776, 186050373007979424, 134747571315375824, 233950336952237376]
private def S1_FP0_M5 : List ℤ := [-48505997115108496, 77680181363237808, -76371622525058304, 242322096259854624, 233950336952237376, 469023378076391424]
private def S1_FP0_B0 : List ℤ := [262144]
private def S1_FP0_B1 : List ℤ := [360755, 262144]
private def S1_FP0_B2 : List ℤ := [284027, -43212, 262144]
private def S1_FP0_B3 : List ℤ := [-1755244, -149719, -477911, 262144]
private def S1_FP0_B4 : List ℤ := [-1149696, 38461, -516856, 70520, 262144]
private def S1_FP0_B5 : List ℤ := [-1865541, 224662, -1017924, 135176, 325163, 262144]
private def S1_FP0_Ms : List (List ℤ) := [S1_FP0_M0, S1_FP0_M1, S1_FP0_M2, S1_FP0_M3, S1_FP0_M4, S1_FP0_M5]
private def S1_FP0_Bs : List (List ℤ) := [S1_FP0_B0, S1_FP0_B1, S1_FP0_B2, S1_FP0_B3, S1_FP0_B4, S1_FP0_B5]
private def S1_FP0_MList : List Mon4 := matToM S1_FP0_Ms

private theorem S1_FP0_meta_ok :
    (decide (0 < S1_FP0_den) && decide (0 < S1_FP0_W) &&
      (S1_FP0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FP0_Ms.length = 6) && decide (S1_FP0_Bs.length = 6) &&
      sqMatOK 6 S1_FP0_Ms && symMat 6 S1_FP0_Ms &&
      rowBatchOK S1_FP0_W S1_FP0_Bs S1_FP0_dk 0 S1_FP0_Ms S1_FP0_Bs) = true := by decide +kernel

private lemma S1_FP0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S1_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP0_den : ℝ) * w a * w b :=
  fBlock_psd S1_FP0_meta_ok w

noncomputable def S1_FP0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S1_FP0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FP0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FP0_sym (a b : ℝ) :
    S1_FP0_val a b = S1_FP0_val b a := by
  have hm := S1_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FP0_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S1_FP0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S1_FP0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FP0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FP0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FP0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FP0_evalM (u v t : ℝ) :
    (S1_FP0_sc : ℝ) * evalM u v t S1_FP0_MList =
      (S1_Cbase : ℝ) * S1_FP0_val u v := by
  have hm := S1_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FP0_MList]
  rw [evalM_matToM u v t S1_FP0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FP0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FP0_sc : ℝ) * (S1_FP0_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FP0_sc S1_FP0_den S1_Cbase; norm_num
  dsimp [S1_FP0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FP0_sc : ℝ) * ((((S1_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FP0_sc : ℝ) * (S1_FP0_den : ℝ) *
          ((((S1_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FP1_den : ℤ := 1152921504606846976
private def S1_FP1_W : ℤ := 18014398509481984
private def S1_FP1_sc : ℤ := 600600000
private def S1_FP1_dk : List ℤ := [19345702139791165882368, 28720810231966753357824, 32203125393588970586112, 869933514533896192, 144166002840567808]
private def S1_FP1_M0 : List ℤ := [73798804099310304, -21627999801133412, -56385736876201008, -10483403251827462, 1807423649900226]
private def S1_FP1_M1 : List ℤ := [-21627999801133412, 115900527302353264, 8229050748565447, -149647355757901152, -161514568943190944]
private def S1_FP1_M2 : List ℤ := [-56385736876201008, 8229050748565447, 166555956877916480, 295227198300187136, 219555999541162688]
private def S1_FP1_M3 : List ℤ := [-10483403251827462, -149647355757901152, 295227198300187136, 832913944607843584, 692555963905052800]
private def S1_FP1_M4 : List ℤ := [1807423649900226, -161514568943190944, 219555999541162688, 692555963905052800, 591310491701501568]
private def S1_FP1_B0 : List ℤ := [262144]
private def S1_FP1_B1 : List ℤ := [-76827, 262144]
private def S1_FP1_B2 : List ℤ := [-200292, -19849, 262144]
private def S1_FP1_B3 : List ℤ := [-37239, -365408, 588227, 262144]
private def S1_FP1_B4 : List ℤ := [6420, -385184, 445454, 199419, 262144]
private def S1_FP1_Ms : List (List ℤ) := [S1_FP1_M0, S1_FP1_M1, S1_FP1_M2, S1_FP1_M3, S1_FP1_M4]
private def S1_FP1_Bs : List (List ℤ) := [S1_FP1_B0, S1_FP1_B1, S1_FP1_B2, S1_FP1_B3, S1_FP1_B4]
private def S1_FP1_MList : List Mon4 := matToM S1_FP1_Ms

private theorem S1_FP1_meta_ok :
    (decide (0 < S1_FP1_den) && decide (0 < S1_FP1_W) &&
      (S1_FP1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FP1_Ms.length = 5) && decide (S1_FP1_Bs.length = 5) &&
      sqMatOK 5 S1_FP1_Ms && symMat 5 S1_FP1_Ms &&
      rowBatchOK S1_FP1_W S1_FP1_Bs S1_FP1_dk 0 S1_FP1_Ms S1_FP1_Bs) = true := by decide +kernel

private lemma S1_FP1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S1_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP1_den : ℝ) * w a * w b :=
  fBlock_psd S1_FP1_meta_ok w

noncomputable def S1_FP1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S1_FP1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FP1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FP1_sym (a b : ℝ) :
    S1_FP1_val a b = S1_FP1_val b a := by
  have hm := S1_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FP1_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S1_FP1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S1_FP1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FP1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FP1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FP1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FP1_evalM (u v t : ℝ) :
    (S1_FP1_sc : ℝ) * evalM u v t S1_FP1_MList =
      (S1_Cbase : ℝ) * S1_FP1_val u v := by
  have hm := S1_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FP1_MList]
  rw [evalM_matToM u v t S1_FP1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FP1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FP1_sc : ℝ) * (S1_FP1_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FP1_sc S1_FP1_den S1_Cbase; norm_num
  dsimp [S1_FP1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FP1_sc : ℝ) * ((((S1_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FP1_sc : ℝ) * (S1_FP1_den : ℝ) *
          ((((S1_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FP2_den : ℤ := 9223372036854775808
private def S1_FP2_W : ℤ := 18014398509481984
private def S1_FP2_sc : ℤ := 75075000
private def S1_FP2_dk : List ℤ := [81732133800113287987200, 87303725983448956928, 392513311283997573120, 3309893126407061504]
private def S1_FP2_M0 : List ℤ := [311789803681414592, -29531137413280952, -141834121763811072, 17954522372042534]
private def S1_FP2_M1 : List ℤ := [-29531137413280952, 3136590040564977, 5307647489201600, -16469866865982080]
private def S1_FP2_M2 : List ℤ := [-141834121763811072, 5307647489201600, 264318790190975744, 354926496992095488]
private def S1_FP2_M3 : List ℤ := [17954522372042534, -16469866865982080, 354926496992095488, 660932340124258048]
private def S1_FP2_B0 : List ℤ := [262144]
private def S1_FP2_B1 : List ℤ := [-24829, 262144]
private def S1_FP2_B2 : List ℤ := [-119253, -6396569, 262144]
private def S1_FP2_B3 : List ℤ := [15096, -11625352, 474391, 262144]
private def S1_FP2_Ms : List (List ℤ) := [S1_FP2_M0, S1_FP2_M1, S1_FP2_M2, S1_FP2_M3]
private def S1_FP2_Bs : List (List ℤ) := [S1_FP2_B0, S1_FP2_B1, S1_FP2_B2, S1_FP2_B3]
private def S1_FP2_MList : List Mon4 := matToM S1_FP2_Ms

private theorem S1_FP2_meta_ok :
    (decide (0 < S1_FP2_den) && decide (0 < S1_FP2_W) &&
      (S1_FP2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FP2_Ms.length = 4) && decide (S1_FP2_Bs.length = 4) &&
      sqMatOK 4 S1_FP2_Ms && symMat 4 S1_FP2_Ms &&
      rowBatchOK S1_FP2_W S1_FP2_Bs S1_FP2_dk 0 S1_FP2_Ms S1_FP2_Bs) = true := by decide +kernel

private lemma S1_FP2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S1_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP2_den : ℝ) * w a * w b :=
  fBlock_psd S1_FP2_meta_ok w

noncomputable def S1_FP2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S1_FP2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FP2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FP2_sym (a b : ℝ) :
    S1_FP2_val a b = S1_FP2_val b a := by
  have hm := S1_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FP2_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S1_FP2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S1_FP2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FP2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FP2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FP2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FP2_evalM (u v t : ℝ) :
    (S1_FP2_sc : ℝ) * evalM u v t S1_FP2_MList =
      (S1_Cbase : ℝ) * S1_FP2_val u v := by
  have hm := S1_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FP2_MList]
  rw [evalM_matToM u v t S1_FP2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FP2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FP2_sc : ℝ) * (S1_FP2_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FP2_sc S1_FP2_den S1_Cbase; norm_num
  dsimp [S1_FP2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FP2_sc : ℝ) * ((((S1_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FP2_sc : ℝ) * (S1_FP2_den : ℝ) *
          ((((S1_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FP3_den : ℤ := 4611686018427387904
private def S1_FP3_W : ℤ := 4398046511104
private def S1_FP3_sc : ℤ := 150150000
private def S1_FP3_dk : List ℤ := [703420420846413938688, 30116945675251040256, 1758264775439548416]
private def S1_FP3_M0 : List ℤ := [42936603476014528, -13673433605393690, -3071202422614957]
private def S1_FP3_M1 : List ℤ := [-13673433605393690, 6196139698497048, 17307934603579162]
private def S1_FP3_M2 : List ℤ := [-3071202422614957, 17307934603579162, 145398251810711840]
private def S1_FP3_B0 : List ℤ := [16384]
private def S1_FP3_B1 : List ℤ := [-5218, 16384]
private def S1_FP3_B2 : List ℤ := [-1172, 145549, 16384]
private def S1_FP3_Ms : List (List ℤ) := [S1_FP3_M0, S1_FP3_M1, S1_FP3_M2]
private def S1_FP3_Bs : List (List ℤ) := [S1_FP3_B0, S1_FP3_B1, S1_FP3_B2]
private def S1_FP3_MList : List Mon4 := matToM S1_FP3_Ms

private theorem S1_FP3_meta_ok :
    (decide (0 < S1_FP3_den) && decide (0 < S1_FP3_W) &&
      (S1_FP3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FP3_Ms.length = 3) && decide (S1_FP3_Bs.length = 3) &&
      sqMatOK 3 S1_FP3_Ms && symMat 3 S1_FP3_Ms &&
      rowBatchOK S1_FP3_W S1_FP3_Bs S1_FP3_dk 0 S1_FP3_Ms S1_FP3_Bs) = true := by decide +kernel

private lemma S1_FP3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S1_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP3_den : ℝ) * w a * w b :=
  fBlock_psd S1_FP3_meta_ok w

noncomputable def S1_FP3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S1_FP3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FP3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FP3_sym (a b : ℝ) :
    S1_FP3_val a b = S1_FP3_val b a := by
  have hm := S1_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FP3_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S1_FP3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S1_FP3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FP3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FP3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FP3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FP3_evalM (u v t : ℝ) :
    (S1_FP3_sc : ℝ) * evalM u v t S1_FP3_MList =
      (S1_Cbase : ℝ) * S1_FP3_val u v := by
  have hm := S1_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FP3_MList]
  rw [evalM_matToM u v t S1_FP3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FP3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FP3_sc : ℝ) * (S1_FP3_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FP3_sc S1_FP3_den S1_Cbase; norm_num
  dsimp [S1_FP3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FP3_sc : ℝ) * ((((S1_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FP3_sc : ℝ) * (S1_FP3_den : ℝ) *
          ((((S1_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FP4_den : ℤ := 18446744073709551616
private def S1_FP4_W : ℤ := 4398046511104
private def S1_FP4_sc : ℤ := 37537500
private def S1_FP4_dk : List ℤ := [80316504211674144, 81489266451690176]
private def S1_FP4_M0 : List ℤ := [17814851235610, -15419145299]
private def S1_FP4_M1 : List ℤ := [-15419145299, 17886479461504]
private def S1_FP4_B0 : List ℤ := [16384]
private def S1_FP4_B1 : List ℤ := [-52, 16384]
private def S1_FP4_Ms : List (List ℤ) := [S1_FP4_M0, S1_FP4_M1]
private def S1_FP4_Bs : List (List ℤ) := [S1_FP4_B0, S1_FP4_B1]
private def S1_FP4_MList : List Mon4 := matToM S1_FP4_Ms

private theorem S1_FP4_meta_ok :
    (decide (0 < S1_FP4_den) && decide (0 < S1_FP4_W) &&
      (S1_FP4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FP4_Ms.length = 2) && decide (S1_FP4_Bs.length = 2) &&
      sqMatOK 2 S1_FP4_Ms && symMat 2 S1_FP4_Ms &&
      rowBatchOK S1_FP4_W S1_FP4_Bs S1_FP4_dk 0 S1_FP4_Ms S1_FP4_Bs) = true := by decide +kernel

private lemma S1_FP4_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S1_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP4_den : ℝ) * w a * w b :=
  fBlock_psd S1_FP4_meta_ok w

noncomputable def S1_FP4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S1_FP4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FP4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FP4_sym (a b : ℝ) :
    S1_FP4_val a b = S1_FP4_val b a := by
  have hm := S1_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FP4_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S1_FP4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S1_FP4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FP4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FP4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FP4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FP4_evalM (u v t : ℝ) :
    (S1_FP4_sc : ℝ) * evalM u v t S1_FP4_MList =
      (S1_Cbase : ℝ) * S1_FP4_val u v := by
  have hm := S1_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FP4_MList]
  rw [evalM_matToM u v t S1_FP4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FP4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FP4_sc : ℝ) * (S1_FP4_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FP4_sc S1_FP4_den S1_Cbase; norm_num
  dsimp [S1_FP4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FP4_sc : ℝ) * ((((S1_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FP4_sc : ℝ) * (S1_FP4_den : ℝ) *
          ((((S1_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FP5_den : ℤ := 18446744073709551616
private def S1_FP5_W : ℤ := 4398046511104
private def S1_FP5_sc : ℤ := 37537500
private def S1_FP5_dk : List ℤ := [80260895034512416]
private def S1_FP5_M0 : List ℤ := [17811457120793]
private def S1_FP5_B0 : List ℤ := [16384]
private def S1_FP5_Ms : List (List ℤ) := [S1_FP5_M0]
private def S1_FP5_Bs : List (List ℤ) := [S1_FP5_B0]
private def S1_FP5_MList : List Mon4 := matToM S1_FP5_Ms

private theorem S1_FP5_meta_ok :
    (decide (0 < S1_FP5_den) && decide (0 < S1_FP5_W) &&
      (S1_FP5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FP5_Ms.length = 1) && decide (S1_FP5_Bs.length = 1) &&
      sqMatOK 1 S1_FP5_Ms && symMat 1 S1_FP5_Ms &&
      rowBatchOK S1_FP5_W S1_FP5_Bs S1_FP5_dk 0 S1_FP5_Ms S1_FP5_Bs) = true := by decide +kernel

private lemma S1_FP5_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S1_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP5_den : ℝ) * w a * w b :=
  fBlock_psd S1_FP5_meta_ok w

noncomputable def S1_FP5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S1_FP5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FP5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FP5_sym (a b : ℝ) :
    S1_FP5_val a b = S1_FP5_val b a := by
  have hm := S1_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FP5_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S1_FP5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S1_FP5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FP5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FP5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FP5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FP5_evalM (u v t : ℝ) :
    (S1_FP5_sc : ℝ) * evalM u v t S1_FP5_MList =
      (S1_Cbase : ℝ) * S1_FP5_val u v := by
  have hm := S1_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FP5_MList]
  rw [evalM_matToM u v t S1_FP5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FP5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FP5_sc : ℝ) * (S1_FP5_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FP5_sc S1_FP5_den S1_Cbase; norm_num
  dsimp [S1_FP5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FP5_sc : ℝ) * ((((S1_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FP5_sc : ℝ) * (S1_FP5_den : ℝ) *
          ((((S1_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FP5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FR0_den : ℤ := 4611686018427387904
private def S1_FR0_W : ℤ := 18014398509481984
private def S1_FR0_sc : ℤ := 150150000
private def S1_FR0_dk : List ℤ := [1663438943146654826496, 37465478110352852910080, 35214543250522112000, 663402021611634688, 1306315537982160896, 511812502716153856]
private def S1_FR0_M0 : List ℤ := [6348744168168583, 24199624343710572, 40781444693880248, -4924698554625092, -67555822704874656, -58216919149087024]
private def S1_FR0_M1 : List ℤ := [24199624343710572, 235211762833172128, 47225292557698224, 35198779647299984, -137453086067143056, -110477077967754768]
private def S1_FR0_M2 : List ℤ := [40781444693880248, 47225292557698224, 344300483108979456, -72580807517555088, -525427481712210368, -458842546600234944]
private def S1_FR0_M3 : List ℤ := [-4924698554625092, 35198779647299984, -72580807517555088, 24220689606955256, 97859762702420112, 87344172905447808]
private def S1_FR0_M4 : List ℤ := [-67555822704874656, -137453086067143056, -525427481712210368, 97859762702420112, 820548782172573184, 713827104155257216]
private def S1_FR0_M5 : List ℤ := [-58216919149087024, -110477077967754768, -458842546600234944, 87344172905447808, 713827104155257216, 621384552030007680]
private def S1_FR0_B0 : List ℤ := [262144]
private def S1_FR0_B1 : List ℤ := [999727, 262144]
private def S1_FR0_B2 : List ℤ := [1684750, -198647, 262144]
private def S1_FR0_B3 : List ℤ := [-203448, 99010, -50611, 262144]
private def S1_FR0_B4 : List ℤ := [-2790845, 220438, -366584, 213526, 262144]
private def S1_FR0_B5 : List ℤ := [-2405039, 204592, -329846, 102468, 144057, 262144]
private def S1_FR0_Ms : List (List ℤ) := [S1_FR0_M0, S1_FR0_M1, S1_FR0_M2, S1_FR0_M3, S1_FR0_M4, S1_FR0_M5]
private def S1_FR0_Bs : List (List ℤ) := [S1_FR0_B0, S1_FR0_B1, S1_FR0_B2, S1_FR0_B3, S1_FR0_B4, S1_FR0_B5]
private def S1_FR0_MList : List Mon4 := matToM S1_FR0_Ms

private theorem S1_FR0_meta_ok :
    (decide (0 < S1_FR0_den) && decide (0 < S1_FR0_W) &&
      (S1_FR0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FR0_Ms.length = 6) && decide (S1_FR0_Bs.length = 6) &&
      sqMatOK 6 S1_FR0_Ms && symMat 6 S1_FR0_Ms &&
      rowBatchOK S1_FR0_W S1_FR0_Bs S1_FR0_dk 0 S1_FR0_Ms S1_FR0_Bs) = true := by decide +kernel

private lemma S1_FR0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S1_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR0_den : ℝ) * w a * w b :=
  fBlock_psd S1_FR0_meta_ok w

noncomputable def S1_FR0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S1_FR0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FR0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FR0_sym (a b : ℝ) :
    S1_FR0_val a b = S1_FR0_val b a := by
  have hm := S1_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FR0_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S1_FR0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S1_FR0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FR0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FR0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FR0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FR0_evalM (u v t : ℝ) :
    (S1_FR0_sc : ℝ) * evalM u v t S1_FR0_MList =
      (S1_Cbase : ℝ) * S1_FR0_val u v := by
  have hm := S1_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FR0_MList]
  rw [evalM_matToM u v t S1_FR0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FR0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FR0_sc : ℝ) * (S1_FR0_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FR0_sc S1_FR0_den S1_Cbase; norm_num
  dsimp [S1_FR0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FR0_sc : ℝ) * ((((S1_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FR0_sc : ℝ) * (S1_FR0_den : ℝ) *
          ((((S1_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FR1_den : ℤ := 2305843009213693952
private def S1_FR1_W : ℤ := 18014398509481984
private def S1_FR1_sc : ℤ := 300300000
private def S1_FR1_dk : List ℤ := [23185991584105023668224, 26745553758979755081728, 15625187508954433847296, 1710028655167537152, 332982914868314112]
private def S1_FR1_M0 : List ℤ := [88449152786796144, -38670578001996520, -38423461979906160, 4681492010931663, 9947324694772078]
private def S1_FR1_M1 : List ℤ := [-38670578001996520, 118935156121548480, 112173971160418384, -65957987651698704, -131202301812927808]
private def S1_FR1_M2 : List ℤ := [-38423461979906160, 112173971160418384, 165455706715199392, 51113934613264800, -44032531337586256]
private def S1_FR1_M3 : List ℤ := [4681492010931663, -65957987651698704, 51113934613264800, 254108263693107584, 229378028667182432]
private def S1_FR1_M4 : List ℤ := [9947324694772078, -131202301812927808, -44032531337586256, 229378028667182432, 263213618481030720]
private def S1_FR1_B0 : List ℤ := [262144]
private def S1_FR1_B1 : List ℤ := [-114613, 262144]
private def S1_FR1_B2 : List ℤ := [-113881, 245054, 262144]
private def S1_FR1_B3 : List ℤ := [13875, -164212, 496499, 262144]
private def S1_FR1_B4 : List ℤ := [29482, -325934, 346878, 216592, 262144]
private def S1_FR1_Ms : List (List ℤ) := [S1_FR1_M0, S1_FR1_M1, S1_FR1_M2, S1_FR1_M3, S1_FR1_M4]
private def S1_FR1_Bs : List (List ℤ) := [S1_FR1_B0, S1_FR1_B1, S1_FR1_B2, S1_FR1_B3, S1_FR1_B4]
private def S1_FR1_MList : List Mon4 := matToM S1_FR1_Ms

private theorem S1_FR1_meta_ok :
    (decide (0 < S1_FR1_den) && decide (0 < S1_FR1_W) &&
      (S1_FR1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FR1_Ms.length = 5) && decide (S1_FR1_Bs.length = 5) &&
      sqMatOK 5 S1_FR1_Ms && symMat 5 S1_FR1_Ms &&
      rowBatchOK S1_FR1_W S1_FR1_Bs S1_FR1_dk 0 S1_FR1_Ms S1_FR1_Bs) = true := by decide +kernel

private lemma S1_FR1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S1_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR1_den : ℝ) * w a * w b :=
  fBlock_psd S1_FR1_meta_ok w

noncomputable def S1_FR1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S1_FR1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FR1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FR1_sym (a b : ℝ) :
    S1_FR1_val a b = S1_FR1_val b a := by
  have hm := S1_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FR1_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S1_FR1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S1_FR1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FR1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FR1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FR1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FR1_evalM (u v t : ℝ) :
    (S1_FR1_sc : ℝ) * evalM u v t S1_FR1_MList =
      (S1_Cbase : ℝ) * S1_FR1_val u v := by
  have hm := S1_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FR1_MList]
  rw [evalM_matToM u v t S1_FR1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FR1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FR1_sc : ℝ) * (S1_FR1_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FR1_sc S1_FR1_den S1_Cbase; norm_num
  dsimp [S1_FR1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FR1_sc : ℝ) * ((((S1_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FR1_sc : ℝ) * (S1_FR1_den : ℝ) *
          ((((S1_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FR2_den : ℤ := 4611686018427387904
private def S1_FR2_W : ℤ := 18014398509481984
private def S1_FR2_sc : ℤ := 150150000
private def S1_FR2_dk : List ℤ := [17735350249259630854144, 360268756731297792, 658172061281157120, 896743489837465600]
private def S1_FR2_M0 : List ℤ := [67658220280965272, -19839548845537632, -33645796718555880, 23409045403666920]
private def S1_FR2_M1 : List ℤ := [-19839548845537632, 5822468793863599, 9866467536262806, -6865098341545672]
private def S1_FR2_M2 : List ℤ := [-33645796718555880, 9866467536262806, 16738276015891102, -11640097770287268]
private def S1_FR2_M3 : List ℤ := [23409045403666920, -6865098341545672, -11640097770287268, 8107452750130192]
private def S1_FR2_B0 : List ℤ := [262144]
private def S1_FR2_B1 : List ℤ := [-76873, 262144]
private def S1_FR2_B2 : List ℤ := [-130368, -4636, 262144]
private def S1_FR2_B3 : List ℤ := [90703, -93813, 161537, 262144]
private def S1_FR2_Ms : List (List ℤ) := [S1_FR2_M0, S1_FR2_M1, S1_FR2_M2, S1_FR2_M3]
private def S1_FR2_Bs : List (List ℤ) := [S1_FR2_B0, S1_FR2_B1, S1_FR2_B2, S1_FR2_B3]
private def S1_FR2_MList : List Mon4 := matToM S1_FR2_Ms

private theorem S1_FR2_meta_ok :
    (decide (0 < S1_FR2_den) && decide (0 < S1_FR2_W) &&
      (S1_FR2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FR2_Ms.length = 4) && decide (S1_FR2_Bs.length = 4) &&
      sqMatOK 4 S1_FR2_Ms && symMat 4 S1_FR2_Ms &&
      rowBatchOK S1_FR2_W S1_FR2_Bs S1_FR2_dk 0 S1_FR2_Ms S1_FR2_Bs) = true := by decide +kernel

private lemma S1_FR2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S1_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR2_den : ℝ) * w a * w b :=
  fBlock_psd S1_FR2_meta_ok w

noncomputable def S1_FR2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S1_FR2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FR2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FR2_sym (a b : ℝ) :
    S1_FR2_val a b = S1_FR2_val b a := by
  have hm := S1_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FR2_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S1_FR2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S1_FR2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FR2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FR2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FR2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FR2_evalM (u v t : ℝ) :
    (S1_FR2_sc : ℝ) * evalM u v t S1_FR2_MList =
      (S1_Cbase : ℝ) * S1_FR2_val u v := by
  have hm := S1_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FR2_MList]
  rw [evalM_matToM u v t S1_FR2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FR2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FR2_sc : ℝ) * (S1_FR2_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FR2_sc S1_FR2_den S1_Cbase; norm_num
  dsimp [S1_FR2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FR2_sc : ℝ) * ((((S1_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FR2_sc : ℝ) * (S1_FR2_den : ℝ) *
          ((((S1_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FR3_den : ℤ := 9223372036854775808
private def S1_FR3_W : ℤ := 4398046511104
private def S1_FR3_sc : ℤ := 75075000
private def S1_FR3_dk : List ℤ := [305686858925780303872, 41817368320182272, 246906924674056192]
private def S1_FR3_M0 : List ℤ := [18664101558532508, -3700823846351550, 42770814227988000]
private def S1_FR3_M1 : List ℤ := [-3700823846351550, 743082952692623, -8484852228877133]
private def S1_FR3_M2 : List ℤ := [42770814227988000, -8484852228877133, 98069861264188992]
private def S1_FR3_B0 : List ℤ := [16384]
private def S1_FR3_B1 : List ℤ := [-3250, 16384]
private def S1_FR3_B2 : List ℤ := [37559, -6920, 16384]
private def S1_FR3_Ms : List (List ℤ) := [S1_FR3_M0, S1_FR3_M1, S1_FR3_M2]
private def S1_FR3_Bs : List (List ℤ) := [S1_FR3_B0, S1_FR3_B1, S1_FR3_B2]
private def S1_FR3_MList : List Mon4 := matToM S1_FR3_Ms

private theorem S1_FR3_meta_ok :
    (decide (0 < S1_FR3_den) && decide (0 < S1_FR3_W) &&
      (S1_FR3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FR3_Ms.length = 3) && decide (S1_FR3_Bs.length = 3) &&
      sqMatOK 3 S1_FR3_Ms && symMat 3 S1_FR3_Ms &&
      rowBatchOK S1_FR3_W S1_FR3_Bs S1_FR3_dk 0 S1_FR3_Ms S1_FR3_Bs) = true := by decide +kernel

private lemma S1_FR3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S1_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR3_den : ℝ) * w a * w b :=
  fBlock_psd S1_FR3_meta_ok w

noncomputable def S1_FR3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S1_FR3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FR3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FR3_sym (a b : ℝ) :
    S1_FR3_val a b = S1_FR3_val b a := by
  have hm := S1_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FR3_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S1_FR3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S1_FR3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FR3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FR3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FR3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FR3_evalM (u v t : ℝ) :
    (S1_FR3_sc : ℝ) * evalM u v t S1_FR3_MList =
      (S1_Cbase : ℝ) * S1_FR3_val u v := by
  have hm := S1_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FR3_MList]
  rw [evalM_matToM u v t S1_FR3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FR3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FR3_sc : ℝ) * (S1_FR3_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FR3_sc S1_FR3_den S1_Cbase; norm_num
  dsimp [S1_FR3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FR3_sc : ℝ) * ((((S1_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FR3_sc : ℝ) * (S1_FR3_den : ℝ) *
          ((((S1_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FR4_den : ℤ := 18446744073709551616
private def S1_FR4_W : ℤ := 4398046511104
private def S1_FR4_sc : ℤ := 37537500
private def S1_FR4_dk : List ℤ := [80261976297362464, 80355603365562112]
private def S1_FR4_M0 : List ℤ := [17811523115840, -661351393]
private def S1_FR4_M1 : List ℤ := [-661351393, 17817237747861]
private def S1_FR4_B0 : List ℤ := [16384]
private def S1_FR4_B1 : List ℤ := [-2, 16384]
private def S1_FR4_Ms : List (List ℤ) := [S1_FR4_M0, S1_FR4_M1]
private def S1_FR4_Bs : List (List ℤ) := [S1_FR4_B0, S1_FR4_B1]
private def S1_FR4_MList : List Mon4 := matToM S1_FR4_Ms

private theorem S1_FR4_meta_ok :
    (decide (0 < S1_FR4_den) && decide (0 < S1_FR4_W) &&
      (S1_FR4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FR4_Ms.length = 2) && decide (S1_FR4_Bs.length = 2) &&
      sqMatOK 2 S1_FR4_Ms && symMat 2 S1_FR4_Ms &&
      rowBatchOK S1_FR4_W S1_FR4_Bs S1_FR4_dk 0 S1_FR4_Ms S1_FR4_Bs) = true := by decide +kernel

private lemma S1_FR4_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S1_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR4_den : ℝ) * w a * w b :=
  fBlock_psd S1_FR4_meta_ok w

noncomputable def S1_FR4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S1_FR4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FR4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FR4_sym (a b : ℝ) :
    S1_FR4_val a b = S1_FR4_val b a := by
  have hm := S1_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FR4_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S1_FR4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S1_FR4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FR4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FR4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FR4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FR4_evalM (u v t : ℝ) :
    (S1_FR4_sc : ℝ) * evalM u v t S1_FR4_MList =
      (S1_Cbase : ℝ) * S1_FR4_val u v := by
  have hm := S1_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FR4_MList]
  rw [evalM_matToM u v t S1_FR4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FR4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FR4_sc : ℝ) * (S1_FR4_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FR4_sc S1_FR4_den S1_Cbase; norm_num
  dsimp [S1_FR4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FR4_sc : ℝ) * ((((S1_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FR4_sc : ℝ) * (S1_FR4_den : ℝ) *
          ((((S1_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_FR5_den : ℤ := 18446744073709551616
private def S1_FR5_W : ℤ := 4398046511104
private def S1_FR5_sc : ℤ := 37537500
private def S1_FR5_dk : List ℤ := [80261407991764000]
private def S1_FR5_M0 : List ℤ := [17811488429219]
private def S1_FR5_B0 : List ℤ := [16384]
private def S1_FR5_Ms : List (List ℤ) := [S1_FR5_M0]
private def S1_FR5_Bs : List (List ℤ) := [S1_FR5_B0]
private def S1_FR5_MList : List Mon4 := matToM S1_FR5_Ms

private theorem S1_FR5_meta_ok :
    (decide (0 < S1_FR5_den) && decide (0 < S1_FR5_W) &&
      (S1_FR5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S1_FR5_Ms.length = 1) && decide (S1_FR5_Bs.length = 1) &&
      sqMatOK 1 S1_FR5_Ms && symMat 1 S1_FR5_Ms &&
      rowBatchOK S1_FR5_W S1_FR5_Bs S1_FR5_dk 0 S1_FR5_Ms S1_FR5_Bs) = true := by decide +kernel

private lemma S1_FR5_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S1_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR5_den : ℝ) * w a * w b :=
  fBlock_psd S1_FR5_meta_ok w

noncomputable def S1_FR5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S1_FR5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S1_FR5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S1_FR5_sym (a b : ℝ) :
    S1_FR5_val a b = S1_FR5_val b a := by
  have hm := S1_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S1_FR5_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S1_FR5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S1_FR5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S1_FR5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S1_FR5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S1_FR5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S1_FR5_evalM (u v t : ℝ) :
    (S1_FR5_sc : ℝ) * evalM u v t S1_FR5_MList =
      (S1_Cbase : ℝ) * S1_FR5_val u v := by
  have hm := S1_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S1_FR5_MList]
  rw [evalM_matToM u v t S1_FR5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S1_FR5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S1_FR5_sc : ℝ) * (S1_FR5_den : ℝ) = (S1_Cbase : ℝ) := by
    unfold S1_FR5_sc S1_FR5_den S1_Cbase; norm_num
  dsimp [S1_FR5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S1_FR5_sc : ℝ) * ((((S1_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S1_FR5_sc : ℝ) * (S1_FR5_den : ℝ) *
          ((((S1_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S1_FR5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S1_P_base_0 : List Mon4 := [⟨0, 0, 0, -21359617066979705438925000⟩, ⟨0, 0, 1, 24986111694133383280987500⟩, ⟨0, 0, 2, 46809889222938347305800000⟩, ⟨0, 0, 3, 25774352096260890172050000⟩, ⟨0, 0, 4, 5349799826053683000000⟩, ⟨0, 0, 5, 10697561146748275800000⟩, ⟨0, 1, 0, 5033865839064801426187500⟩, ⟨0, 1, 1, -6830578513011139586700000⟩, ⟨0, 1, 2, -4434095652234801653100000⟩, ⟨0, 1, 3, -8212264223399450214000000⟩, ⟨0, 1, 4, -4630369333289700000⟩, ⟨0, 2, 0, 36272191634234013508050000⟩]
private def S1_P_base_1 : List Mon4 := [⟨0, 2, 1, -13147743376525391558925000⟩, ⟨0, 2, 2, -21291043583010178777800000⟩, ⟨0, 2, 3, -1831192223589107829450000⟩, ⟨0, 3, 0, -17270119138998186285825000⟩, ⟨0, 3, 1, -12455530160597161337700000⟩, ⟨0, 3, 2, 2695866903792853190400000⟩, ⟨0, 4, 0, -19624480671098049371625000⟩, ⟨0, 4, 1, -294541499278472808862500⟩, ⟨0, 5, 0, -13218415745382154769962500⟩, ⟨1, 0, 0, 5033865839064801426187500⟩, ⟨1, 0, 1, -6830578513011139586700000⟩, ⟨1, 0, 2, -4434095652234801653100000⟩]
private def S1_P_base_2 : List Mon4 := [⟨1, 0, 3, -8212264223399450214000000⟩, ⟨1, 0, 4, -4630369333289700000⟩, ⟨1, 1, 0, 29265398217575300217937500⟩, ⟨1, 1, 1, -26800972875271319524800000⟩, ⟨1, 1, 2, -76857468603974128870800000⟩, ⟨1, 1, 3, 3700002303613112296800000⟩, ⟨1, 1, 4, -48116495951451727800000⟩, ⟨1, 2, 0, -1075517905379225182875000⟩, ⟨1, 2, 1, -144998125673810409000000⟩, ⟨1, 2, 2, 25433731310332637592300000⟩, ⟨1, 2, 3, 10395164044386977856000000⟩, ⟨1, 3, 0, -33147018119154420280800000⟩]
private def S1_P_base_3 : List Mon4 := [⟨1, 3, 1, -44505063574987079064000000⟩, ⟨1, 3, 2, 3025997470622403827550000⟩, ⟨1, 4, 0, 7925530362249515402887500⟩, ⟨1, 4, 1, -94601024772683953824300000⟩, ⟨1, 5, 0, 22386096121417968101662500⟩, ⟨2, 0, 0, 36272191634234013508050000⟩, ⟨2, 0, 1, -13147743376525391558925000⟩, ⟨2, 0, 2, -21291043583010178777800000⟩, ⟨2, 0, 3, -1831192223589107829450000⟩, ⟨2, 1, 0, -1075517905379225182875000⟩, ⟨2, 1, 1, -144998125673810409000000⟩, ⟨2, 1, 2, 25433731310332637592300000⟩]
private def S1_P_base_4 : List Mon4 := [⟨2, 1, 3, 10395164044386977856000000⟩, ⟨2, 2, 0, -80774849228783672862900000⟩, ⟨2, 2, 1, 88836478745035953231300000⟩, ⟨2, 2, 2, 28550010837553295290200000⟩, ⟨2, 2, 3, 87398308458418419912450000⟩, ⟨2, 3, 0, -28189175110690554460500000⟩, ⟨2, 3, 1, 165038342658357290522400000⟩, ⟨2, 3, 2, 22106753802787536983100000⟩, ⟨2, 4, 0, 85335154791623185899450000⟩, ⟨2, 4, 1, 198178294737630164282325000⟩, ⟨2, 5, 0, 94268931776808900786675000⟩, ⟨3, 0, 0, -17270119138998186285825000⟩]
private def S1_P_base_5 : List Mon4 := [⟨3, 0, 1, -12455530160597161337700000⟩, ⟨3, 0, 2, 2695866903792853190400000⟩, ⟨3, 1, 0, -33147018119154420280800000⟩, ⟨3, 1, 1, -44505063574987079064000000⟩, ⟨3, 1, 2, 3025997470622403827550000⟩, ⟨3, 2, 0, -28189175110690554460500000⟩, ⟨3, 2, 1, 165038342658357290522400000⟩, ⟨3, 2, 2, 22106753802787536983100000⟩, ⟨3, 3, 0, 18207086051038709799975000⟩, ⟨3, 3, 1, 429235636219032719076000000⟩, ⟨3, 3, 2, -162779582451138975872550000⟩, ⟨3, 4, 0, -100141246446972164909475000⟩]
private def S1_P_base_6 : List Mon4 := [⟨3, 4, 1, 332753771561933803781700000⟩, ⟨3, 5, 0, -75749146615482411496425000⟩, ⟨4, 0, 0, -19624480671098049371625000⟩, ⟨4, 0, 1, -294541499278472808862500⟩, ⟨4, 1, 0, 7925530362249515402887500⟩, ⟨4, 1, 1, -94601024772683953824300000⟩, ⟨4, 2, 0, 85335154791623185899450000⟩, ⟨4, 2, 1, 198178294737630164282325000⟩, ⟨4, 3, 0, -100141246446972164909475000⟩, ⟨4, 3, 1, 332753771561933803781700000⟩, ⟨4, 4, 0, -440869367942627067669225000⟩, ⟨4, 4, 1, 353152999480739809788937500⟩]
private def S1_P_base_7 : List Mon4 := [⟨4, 5, 0, -321646505932459836741112500⟩, ⟨5, 0, 0, -13218415745382154769962500⟩, ⟨5, 1, 0, 22386096121417968101662500⟩, ⟨5, 2, 0, 94268931776808900786675000⟩, ⟨5, 3, 0, -75749146615482411496425000⟩, ⟨5, 4, 0, -321646505932459836741112500⟩, ⟨5, 5, 0, -186505410137980092496837500⟩]
def S1_P_base_qs : List (List Mon4) := [S1_P_base_0, S1_P_base_1, S1_P_base_2, S1_P_base_3, S1_P_base_4, S1_P_base_5, S1_P_base_6, S1_P_base_7]
private def S1_R_base_0 : List Mon4 := [⟨0, 0, 0, -9204949238287462009350000⟩, ⟨0, 0, 1, 22361001302088956969962500⟩, ⟨0, 0, 2, 20312414749982184429600000⟩, ⟨0, 0, 3, 5591457723089075988150000⟩, ⟨0, 0, 4, 5348800391686752000000⟩, ⟨0, 0, 5, 10697579950588931400000⟩, ⟨0, 1, 0, 6612481829540139915862500⟩, ⟨0, 1, 1, -10779256523205027107250000⟩, ⟨0, 1, 2, -5957816319711127571700000⟩, ⟨0, 1, 3, -1111357401059370465000000⟩, ⟨0, 1, 4, -198603823317900000⟩, ⟨0, 2, 0, 21332794873166298522000000⟩]
private def S1_R_base_1 : List Mon4 := [⟨0, 2, 1, -16974685981013051115825000⟩, ⟨0, 2, 2, -10098483954190644012000000⟩, ⟨0, 2, 3, 12857447487603032564250000⟩, ⟨0, 3, 0, -7233219864844065217125000⟩, ⟨0, 3, 1, 572334000088250550150000⟩, ⟨0, 3, 2, 7029736136117352758100000⟩, ⟨0, 4, 0, -15194754556379134136400000⟩, ⟨0, 4, 1, 12623581234073211364462500⟩, ⟨0, 5, 0, -5226402267700306530337500⟩, ⟨1, 0, 0, 6612481829540139915862500⟩, ⟨1, 0, 1, -10779256523205027107250000⟩, ⟨1, 0, 2, -5957816319711127571700000⟩]
private def S1_R_base_2 : List Mon4 := [⟨1, 0, 3, -1111357401059370465000000⟩, ⟨1, 0, 4, -198603823317900000⟩, ⟨1, 1, 0, 12082470012475178991675000⟩, ⟨1, 1, 1, -5075962974683556330375000⟩, ⟨1, 1, 2, -15031236306965671843050000⟩, ⟨1, 1, 3, 201752609126847678900000⟩, ⟨1, 1, 4, -48137383257261998700000⟩, ⟨1, 2, 0, 13409775890667035504625000⟩, ⟨1, 2, 1, 46678958971350220289775000⟩, ⟨1, 2, 2, 6296972205714008718900000⟩, ⟨1, 2, 3, -2548000329916509768300000⟩, ⟨1, 3, 0, 24163483321312925089500000⟩]
private def S1_R_base_3 : List Mon4 := [⟨1, 3, 1, 557145074596363227975000⟩, ⟨1, 3, 2, -40628580978279580336050000⟩, ⟨1, 4, 0, -19729464797325398002387500⟩, ⟨1, 4, 1, -55370524349905778538525000⟩, ⟨1, 5, 0, -30241840192352712098175000⟩, ⟨2, 0, 0, 21332794873166298522000000⟩, ⟨2, 0, 1, -16974685981013051115825000⟩, ⟨2, 0, 2, -10098483954190644012000000⟩, ⟨2, 0, 3, 12857447487603032564250000⟩, ⟨2, 1, 0, 13409775890667035504625000⟩, ⟨2, 1, 1, 46678958971350220289775000⟩, ⟨2, 1, 2, 6296972205714008718900000⟩]
private def S1_R_base_4 : List Mon4 := [⟨2, 1, 3, -2548000329916509768300000⟩, ⟨2, 2, 0, 13686973490155165275075000⟩, ⟨2, 2, 1, 55962526638426474066000000⟩, ⟨2, 2, 2, 4383804857449747629900000⟩, ⟨2, 2, 3, 29522581096220876814150000⟩, ⟨2, 3, 0, -41896163792405343746325000⟩, ⟨2, 3, 1, 5012159563659188966025000⟩, ⟨2, 3, 2, 4148481019559025949800000⟩, ⟨2, 4, 0, -61787766178514813311875000⟩, ⟨2, 4, 1, 41909892214332160643625000⟩, ⟨2, 5, 0, -25817048956155116559900000⟩, ⟨3, 0, 0, -7233219864844065217125000⟩]
private def S1_R_base_5 : List Mon4 := [⟨3, 0, 1, 572334000088250550150000⟩, ⟨3, 0, 2, 7029736136117352758100000⟩, ⟨3, 1, 0, 24163483321312925089500000⟩, ⟨3, 1, 1, 557145074596363227975000⟩, ⟨3, 1, 2, -40628580978279580336050000⟩, ⟨3, 2, 0, -41896163792405343746325000⟩, ⟨3, 2, 1, 5012159563659188966025000⟩, ⟨3, 2, 2, 4148481019559025949800000⟩, ⟨3, 3, 0, -47036503003614538213800000⟩, ⟨3, 3, 1, 66747087985173226155525000⟩, ⟨3, 3, 2, -85956577244256533764950000⟩, ⟨3, 4, 0, 1266658270327014815250000⟩]
private def S1_R_base_6 : List Mon4 := [⟨3, 4, 1, 70140262597050507286425000⟩, ⟨3, 5, 0, 1222759755388585814400000⟩, ⟨4, 0, 0, -15194754556379134136400000⟩, ⟨4, 0, 1, 12623581234073211364462500⟩, ⟨4, 1, 0, -19729464797325398002387500⟩, ⟨4, 1, 1, -55370524349905778538525000⟩, ⟨4, 2, 0, -61787766178514813311875000⟩, ⟨4, 2, 1, 41909892214332160643625000⟩, ⟨4, 3, 0, 1266658270327014815250000⟩, ⟨4, 3, 1, 70140262597050507286425000⟩, ⟨4, 4, 0, 49354821847333267239975000⟩, ⟨4, 4, 1, 140443080953487658959112500⟩]
private def S1_R_base_7 : List Mon4 := [⟨4, 5, 0, 37188157256205826207837500⟩, ⟨5, 0, 0, -5226402267700306530337500⟩, ⟨5, 1, 0, -30241840192352712098175000⟩, ⟨5, 2, 0, -25817048956155116559900000⟩, ⟨5, 3, 0, 1222759755388585814400000⟩, ⟨5, 4, 0, 37188157256205826207837500⟩, ⟨5, 5, 0, 8112580269290236214475000⟩]
def S1_R_base_qs : List (List Mon4) := [S1_R_base_0, S1_R_base_1, S1_R_base_2, S1_R_base_3, S1_R_base_4, S1_R_base_5, S1_R_base_6, S1_R_base_7]

noncomputable def S1_P_fn (a b c : ℝ) : ℝ := S1_FP0_val a b * projectedPower a b c 0 + S1_FP1_val a b * projectedPower a b c 1 + S1_FP2_val a b * projectedPower a b c 2 + S1_FP3_val a b * projectedPower a b c 3 + S1_FP4_val a b * projectedPower a b c 4 + S1_FP5_val a b * projectedPower a b c 5

lemma S1_P_sym (a b c : ℝ) : S1_P_fn a b c = S1_P_fn b a c := by
  dsimp [S1_P_fn]
  rw [S1_FP0_sym a b, projectedPower_swapUV_0 a b c, S1_FP1_sym a b, projectedPower_swapUV_1 a b c, S1_FP2_sym a b, projectedPower_swapUV_2 a b c, S1_FP3_sym a b, projectedPower_swapUV_3 a b c, S1_FP4_sym a b, projectedPower_swapUV_4 a b c, S1_FP5_sym a b, projectedPower_swapUV_5 a b c]

lemma S1_P_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S1_P_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S1_P_fn, S1_FP0_val, S1_FP1_val, S1_FP2_val, S1_FP3_val, S1_FP4_val, S1_FP5_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S1_FP0_psd (n := 6) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S1_FP1_psd (n := 5) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S1_FP2_psd (n := 4) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S1_FP3_psd (n := 3) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S1_FP4_psd (n := 2) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S1_FP5_psd (n := 1) (k := 5)
  linarith only [h0, h1, h2, h3, h4, h5]

private def S1_P_raw_qs : List (List Mon4) := mulTermsByM S1_FP0_MList (scaleM S1_FP0_sc q0_r) ++ mulTermsByM S1_FP1_MList (scaleM S1_FP1_sc q1_r) ++ mulTermsByM S1_FP2_MList (scaleM S1_FP2_sc q2_r) ++ mulTermsByM S1_FP3_MList (scaleM S1_FP3_sc q3_r) ++ mulTermsByM S1_FP4_MList (scaleM S1_FP4_sc q4_r) ++ mulTermsByM S1_FP5_MList (scaleM S1_FP5_sc q5_r)

private theorem S1_P_raw_bounds :
    (S1_P_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S1_P_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S1_P_raw_qs.length ≤ 1024 ∧ S1_P_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S1_P_raw_qs) (toSTreeM S1_P_base_qs) = true := by decide +kernel

lemma S1_P_base_eq (u v t : ℝ) :
    evalMM u v t S1_P_base_qs = (S1_Cbase : ℝ) * S1_P_fn u v t := by
  have hb := S1_P_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S1_FP0_MList (scaleM S1_FP0_sc q0_r)) =
      (S1_Cbase : ℝ) * (S1_FP0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S1_FP0_evalM u v t
    calc ((S1_FP0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S1_FP0_MList
        = projectedPower u v t 0 * ((S1_FP0_sc : ℝ) * evalM u v t S1_FP0_MList) := by ring
      _ = projectedPower u v t 0 * ((S1_Cbase : ℝ) * S1_FP0_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FP0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S1_FP1_MList (scaleM S1_FP1_sc q1_r)) =
      (S1_Cbase : ℝ) * (S1_FP1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S1_FP1_evalM u v t
    calc ((S1_FP1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S1_FP1_MList
        = projectedPower u v t 1 * ((S1_FP1_sc : ℝ) * evalM u v t S1_FP1_MList) := by ring
      _ = projectedPower u v t 1 * ((S1_Cbase : ℝ) * S1_FP1_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FP1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S1_FP2_MList (scaleM S1_FP2_sc q2_r)) =
      (S1_Cbase : ℝ) * (S1_FP2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S1_FP2_evalM u v t
    calc ((S1_FP2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S1_FP2_MList
        = projectedPower u v t 2 * ((S1_FP2_sc : ℝ) * evalM u v t S1_FP2_MList) := by ring
      _ = projectedPower u v t 2 * ((S1_Cbase : ℝ) * S1_FP2_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FP2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S1_FP3_MList (scaleM S1_FP3_sc q3_r)) =
      (S1_Cbase : ℝ) * (S1_FP3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S1_FP3_evalM u v t
    calc ((S1_FP3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S1_FP3_MList
        = projectedPower u v t 3 * ((S1_FP3_sc : ℝ) * evalM u v t S1_FP3_MList) := by ring
      _ = projectedPower u v t 3 * ((S1_Cbase : ℝ) * S1_FP3_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FP3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S1_FP4_MList (scaleM S1_FP4_sc q4_r)) =
      (S1_Cbase : ℝ) * (S1_FP4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S1_FP4_evalM u v t
    calc ((S1_FP4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S1_FP4_MList
        = projectedPower u v t 4 * ((S1_FP4_sc : ℝ) * evalM u v t S1_FP4_MList) := by ring
      _ = projectedPower u v t 4 * ((S1_Cbase : ℝ) * S1_FP4_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FP4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S1_FP5_MList (scaleM S1_FP5_sc q5_r)) =
      (S1_Cbase : ℝ) * (S1_FP5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S1_FP5_evalM u v t
    calc ((S1_FP5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S1_FP5_MList
        = projectedPower u v t 5 * ((S1_FP5_sc : ℝ) * evalM u v t S1_FP5_MList) := by ring
      _ = projectedPower u v t 5 * ((S1_Cbase : ℝ) * S1_FP5_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FP5_val u v * projectedPower u v t 5) := by ring
  dsimp [S1_P_raw_qs, S1_P_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5]


noncomputable def S1_R_fn (a b c : ℝ) : ℝ := S1_FR0_val a b * projectedPower a b c 0 + S1_FR1_val a b * projectedPower a b c 1 + S1_FR2_val a b * projectedPower a b c 2 + S1_FR3_val a b * projectedPower a b c 3 + S1_FR4_val a b * projectedPower a b c 4 + S1_FR5_val a b * projectedPower a b c 5

lemma S1_R_sym (a b c : ℝ) : S1_R_fn a b c = S1_R_fn b a c := by
  dsimp [S1_R_fn]
  rw [S1_FR0_sym a b, projectedPower_swapUV_0 a b c, S1_FR1_sym a b, projectedPower_swapUV_1 a b c, S1_FR2_sym a b, projectedPower_swapUV_2 a b c, S1_FR3_sym a b, projectedPower_swapUV_3 a b c, S1_FR4_sym a b, projectedPower_swapUV_4 a b c, S1_FR5_sym a b, projectedPower_swapUV_5 a b c]

lemma S1_R_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S1_R_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S1_R_fn, S1_FR0_val, S1_FR1_val, S1_FR2_val, S1_FR3_val, S1_FR4_val, S1_FR5_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S1_FR0_psd (n := 6) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S1_FR1_psd (n := 5) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S1_FR2_psd (n := 4) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S1_FR3_psd (n := 3) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S1_FR4_psd (n := 2) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S1_FR5_psd (n := 1) (k := 5)
  linarith only [h0, h1, h2, h3, h4, h5]

private def S1_R_raw_qs : List (List Mon4) := mulTermsByM S1_FR0_MList (scaleM S1_FR0_sc q0_r) ++ mulTermsByM S1_FR1_MList (scaleM S1_FR1_sc q1_r) ++ mulTermsByM S1_FR2_MList (scaleM S1_FR2_sc q2_r) ++ mulTermsByM S1_FR3_MList (scaleM S1_FR3_sc q3_r) ++ mulTermsByM S1_FR4_MList (scaleM S1_FR4_sc q4_r) ++ mulTermsByM S1_FR5_MList (scaleM S1_FR5_sc q5_r)

private theorem S1_R_raw_bounds :
    (S1_R_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S1_R_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S1_R_raw_qs.length ≤ 1024 ∧ S1_R_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S1_R_raw_qs) (toSTreeM S1_R_base_qs) = true := by decide +kernel

lemma S1_R_base_eq (u v t : ℝ) :
    evalMM u v t S1_R_base_qs = (S1_Cbase : ℝ) * S1_R_fn u v t := by
  have hb := S1_R_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S1_FR0_MList (scaleM S1_FR0_sc q0_r)) =
      (S1_Cbase : ℝ) * (S1_FR0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S1_FR0_evalM u v t
    calc ((S1_FR0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S1_FR0_MList
        = projectedPower u v t 0 * ((S1_FR0_sc : ℝ) * evalM u v t S1_FR0_MList) := by ring
      _ = projectedPower u v t 0 * ((S1_Cbase : ℝ) * S1_FR0_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FR0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S1_FR1_MList (scaleM S1_FR1_sc q1_r)) =
      (S1_Cbase : ℝ) * (S1_FR1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S1_FR1_evalM u v t
    calc ((S1_FR1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S1_FR1_MList
        = projectedPower u v t 1 * ((S1_FR1_sc : ℝ) * evalM u v t S1_FR1_MList) := by ring
      _ = projectedPower u v t 1 * ((S1_Cbase : ℝ) * S1_FR1_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FR1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S1_FR2_MList (scaleM S1_FR2_sc q2_r)) =
      (S1_Cbase : ℝ) * (S1_FR2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S1_FR2_evalM u v t
    calc ((S1_FR2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S1_FR2_MList
        = projectedPower u v t 2 * ((S1_FR2_sc : ℝ) * evalM u v t S1_FR2_MList) := by ring
      _ = projectedPower u v t 2 * ((S1_Cbase : ℝ) * S1_FR2_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FR2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S1_FR3_MList (scaleM S1_FR3_sc q3_r)) =
      (S1_Cbase : ℝ) * (S1_FR3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S1_FR3_evalM u v t
    calc ((S1_FR3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S1_FR3_MList
        = projectedPower u v t 3 * ((S1_FR3_sc : ℝ) * evalM u v t S1_FR3_MList) := by ring
      _ = projectedPower u v t 3 * ((S1_Cbase : ℝ) * S1_FR3_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FR3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S1_FR4_MList (scaleM S1_FR4_sc q4_r)) =
      (S1_Cbase : ℝ) * (S1_FR4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S1_FR4_evalM u v t
    calc ((S1_FR4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S1_FR4_MList
        = projectedPower u v t 4 * ((S1_FR4_sc : ℝ) * evalM u v t S1_FR4_MList) := by ring
      _ = projectedPower u v t 4 * ((S1_Cbase : ℝ) * S1_FR4_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FR4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S1_FR5_MList (scaleM S1_FR5_sc q5_r)) =
      (S1_Cbase : ℝ) * (S1_FR5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S1_FR5_evalM u v t
    calc ((S1_FR5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S1_FR5_MList
        = projectedPower u v t 5 * ((S1_FR5_sc : ℝ) * evalM u v t S1_FR5_MList) := by ring
      _ = projectedPower u v t 5 * ((S1_Cbase : ℝ) * S1_FR5_val u v) := by rw [hm]
      _ = (S1_Cbase : ℝ) * (S1_FR5_val u v * projectedPower u v t 5) := by ring
  dsimp [S1_R_raw_qs, S1_R_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5]

end Sphere.Work.M604
