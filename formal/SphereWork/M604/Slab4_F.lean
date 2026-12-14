import SphereWork.M604.QPolys
import SphereWork.M604.Helpers

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S4_Ctot : ℤ := 18333207315414921119331778560000
def S4_Cbase : ℤ := 305553455256915351988862976000
lemma S4_Ctot_pos : (0 : ℝ) < (S4_Ctot : ℝ) := by unfold S4_Ctot; norm_num
lemma S4_Cbase_pos : (0 : ℝ) < (S4_Cbase : ℝ) := by unfold S4_Cbase; norm_num
lemma S4_Ctot_eq : (S4_Ctot : ℝ) = 60 * (S4_Cbase : ℝ) := by
  unfold S4_Ctot S4_Cbase; norm_num

private def S4_FP0_den : ℤ := 2305843009213693952
private def S4_FP0_W : ℤ := 73786976294838206464
private def S4_FP0_sc : ℤ := 132512688000
private def S4_FP0_dk : List ℤ := [233591963298171021426688, 152382224232635059666944, 445054003199034261504, 36008639149643923456, 189897683530349019136, 162408878579422068736, 57859330037981904896]
private def S4_FP0_M0 : List ℤ := [55694278069200720, 48866153247062000, 51862988110098872, -8559730037047197, -197314998866375936, -266330412030305088, -45179739590215392]
private def S4_FP0_M1 : List ℤ := [48866153247062000, 79208767388171824, -26221696918202208, 5500030058895163, -23667076424728192, -144448993277756544, -120306699107049552]
private def S4_FP0_M2 : List ℤ := [51862988110098872, -26221696918202208, 190015756903531328, -33678533096949128, -479068709845466752, -424373664575424448, 117271649750937280]
private def S4_FP0_M3 : List ℤ := [-8559730037047197, 5500030058895163, -33678533096949128, 5989113023795500, 83902228793870000, 72923549276376752, -21964881207558920]
private def S4_FP0_M4 : List ℤ := [-197314998866375936, -23667076424728192, -479068709845466752, 83902228793870000, 1314539887394621696, 1311144231765427712, -171985796763743616]
private def S4_FP0_M5 : List ℤ := [-266330412030305088, -144448993277756544, -424373664575424448, 72923549276376752, 1311144231765427712, 1493193330208124928, 17797399244985964]
private def S4_FP0_M6 : List ℤ := [-45179739590215392, -120306699107049552, 117271649750937280, -21964881207558920, -171985796763743616, 17797399244985964, 215854929910409472]
private def S4_FP0_B0 : List ℤ := [4194304]
private def S4_FP0_B1 : List ℤ := [3680189, 4194304]
private def S4_FP0_B2 : List ℤ := [3905885, -8280790, 4194304]
private def S4_FP0_B3 : List ℤ := [-644647, 1502039, -820100, 4194304]
private def S4_FP0_B4 : List ℤ := [-14860110, 17255064, -9479488, 2133159, 4194304]
private def S4_FP0_B5 : List ℤ := [-20057771, 10302102, -7079441, -990765, 3780237, 4194304]
private def S4_FP0_B6 : List ℤ := [-3402559, -9312576, 3497457, -2100862, -253753, 2397845, 4194304]
private def S4_FP0_Ms : List (List ℤ) := [S4_FP0_M0, S4_FP0_M1, S4_FP0_M2, S4_FP0_M3, S4_FP0_M4, S4_FP0_M5, S4_FP0_M6]
private def S4_FP0_Bs : List (List ℤ) := [S4_FP0_B0, S4_FP0_B1, S4_FP0_B2, S4_FP0_B3, S4_FP0_B4, S4_FP0_B5, S4_FP0_B6]
private def S4_FP0_MList : List Mon4 := matToM S4_FP0_Ms

private theorem S4_FP0_meta_ok :
    (decide (0 < S4_FP0_den) && decide (0 < S4_FP0_W) &&
      (S4_FP0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FP0_Ms.length = 7) && decide (S4_FP0_Bs.length = 7) &&
      sqMatOK 7 S4_FP0_Ms && symMat 7 S4_FP0_Ms &&
      rowBatchOK S4_FP0_W S4_FP0_Bs S4_FP0_dk 0 S4_FP0_Ms S4_FP0_Bs) = true := by decide +kernel

private lemma S4_FP0_psd (w : Fin 7 → ℝ) :
    0 ≤ ∑ a : Fin 7, ∑ b : Fin 7,
      (((S4_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP0_den : ℝ) * w a * w b :=
  fBlock_psd S4_FP0_meta_ok w

noncomputable def S4_FP0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    (((S4_FP0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FP0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FP0_sym (a b : ℝ) :
    S4_FP0_val a b = S4_FP0_val b a := by
  have hm := S4_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FP0_Ms.length = 7 := hm.1.1.1.1.2
  have hsq : sqMatOK 7 S4_FP0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 7 S4_FP0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FP0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FP0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FP0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FP0_evalM (u v t : ℝ) :
    (S4_FP0_sc : ℝ) * evalM u v t S4_FP0_MList =
      (S4_Cbase : ℝ) * S4_FP0_val u v := by
  have hm := S4_FP0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FP0_MList]
  rw [evalM_matToM u v t S4_FP0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FP0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FP0_sc : ℝ) * (S4_FP0_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FP0_sc S4_FP0_den S4_Cbase; norm_num
  dsimp [S4_FP0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FP0_sc : ℝ) * ((((S4_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FP0_sc : ℝ) * (S4_FP0_den : ℝ) *
          ((((S4_FP0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FP1_den : ℤ := 2305843009213693952
private def S4_FP1_W : ℤ := 73786976294838206464
private def S4_FP1_sc : ℤ := 132512688000
private def S4_FP1_dk : List ℤ := [486192722635167704809472, 771680751093665186709504, 806013271744562881101824, 425855866661184208896, 268868667717397250048, 48971525498918141952]
private def S4_FP1_M0 : List ℤ := [115918992190303216, -6908652503837527, 53577181626766504, 25509688849127992, -213829897330442624, -177779807678742752]
private def S4_FP1_M1 : List ℤ := [-6908652503837527, 184396396590554336, 139078332624681168, -252245302426473888, -575458794933203072, -253493502191914208]
private def S4_FP1_M2 : List ℤ := [53577181626766504, 139078332624681168, 326950197836302784, 220126575961833184, -345322925021522304, -359829592224446848]
private def S4_FP1_M3 : List ℤ := [25509688849127992, -252245302426473888, 220126575961833184, 1189257130075860480, 1190755393305047808, 167086888273831424]
private def S4_FP1_M4 : List ℤ := [-213829897330442624, -575458794933203072, -345322925021522304, 1190755393305047808, 2501099486298267136, 1092714367284533248]
private def S4_FP1_M5 : List ℤ := [-177779807678742752, -253493502191914208, -359829592224446848, 167086888273831424, 1092714367284533248, 679856145241240832]
private def S4_FP1_B0 : List ℤ := [4194304]
private def S4_FP1_B1 : List ℤ := [-249980, 4194304]
private def S4_FP1_B2 : List ℤ := [1938613, 3243397, 4194304]
private def S4_FP1_B3 : List ℤ := [923031, -5715835, 8778882, 4194304]
private def S4_FP1_B4 : List ℤ := [-7737128, -13409401, 4547675, 5254182, 4194304]
private def S4_FP1_B5 : List ℤ := [-6432707, -6020502, -1602981, 1648735, 2795470, 4194304]
private def S4_FP1_Ms : List (List ℤ) := [S4_FP1_M0, S4_FP1_M1, S4_FP1_M2, S4_FP1_M3, S4_FP1_M4, S4_FP1_M5]
private def S4_FP1_Bs : List (List ℤ) := [S4_FP1_B0, S4_FP1_B1, S4_FP1_B2, S4_FP1_B3, S4_FP1_B4, S4_FP1_B5]
private def S4_FP1_MList : List Mon4 := matToM S4_FP1_Ms

private theorem S4_FP1_meta_ok :
    (decide (0 < S4_FP1_den) && decide (0 < S4_FP1_W) &&
      (S4_FP1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FP1_Ms.length = 6) && decide (S4_FP1_Bs.length = 6) &&
      sqMatOK 6 S4_FP1_Ms && symMat 6 S4_FP1_Ms &&
      rowBatchOK S4_FP1_W S4_FP1_Bs S4_FP1_dk 0 S4_FP1_Ms S4_FP1_Bs) = true := by decide +kernel

private lemma S4_FP1_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S4_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP1_den : ℝ) * w a * w b :=
  fBlock_psd S4_FP1_meta_ok w

noncomputable def S4_FP1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S4_FP1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FP1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FP1_sym (a b : ℝ) :
    S4_FP1_val a b = S4_FP1_val b a := by
  have hm := S4_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FP1_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S4_FP1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S4_FP1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FP1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FP1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FP1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FP1_evalM (u v t : ℝ) :
    (S4_FP1_sc : ℝ) * evalM u v t S4_FP1_MList =
      (S4_Cbase : ℝ) * S4_FP1_val u v := by
  have hm := S4_FP1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FP1_MList]
  rw [evalM_matToM u v t S4_FP1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FP1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FP1_sc : ℝ) * (S4_FP1_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FP1_sc S4_FP1_den S4_Cbase; norm_num
  dsimp [S4_FP1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FP1_sc : ℝ) * ((((S4_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FP1_sc : ℝ) * (S4_FP1_den : ℝ) *
          ((((S4_FP1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FP2_den : ℤ := 2305843009213693952
private def S4_FP2_W : ℤ := 18014398509481984
private def S4_FP2_sc : ℤ := 132512688000
private def S4_FP2_dk : List ℤ := [12665074191430372556800, 1773927369337451839488, 11454818841058607104, 24657400127243157504, 6617328146662293504]
private def S4_FP2_M0 : List ℤ := [48315037977093648, -6853542526009742, -19056122452828360, -12749451339455788, -26730693386856404]
private def S4_FP2_M1 : List ℤ := [-6853542526009742, 7740825177174451, 19078160849439412, -49780546934179496, -78003019902575632]
private def S4_FP2_M2 : List ℤ := [-19056122452828360, 19078160849439412, 47186027396734320, -119917166439035232, -187564321473940928]
private def S4_FP2_M3 : List ℤ := [-12749451339455788, -49780546934179496, -119917166439035232, 397030345343161536, 631200275414852480]
private def S4_FP2_M4 : List ℤ := [-26730693386856404, -78003019902575632, -187564321473940928, 631200275414852480, 1004393546455140864]
private def S4_FP2_B0 : List ℤ := [262144]
private def S4_FP2_B1 : List ℤ := [-37187, 262144]
private def S4_FP2_B2 : List ℤ := [-103397, 634342, 262144]
private def S4_FP2_B3 : List ℤ := [-69177, -1998491, -655614, 262144]
private def S4_FP2_B4 : List ℤ := [-145038, -3168622, -1069761, 349421, 262144]
private def S4_FP2_Ms : List (List ℤ) := [S4_FP2_M0, S4_FP2_M1, S4_FP2_M2, S4_FP2_M3, S4_FP2_M4]
private def S4_FP2_Bs : List (List ℤ) := [S4_FP2_B0, S4_FP2_B1, S4_FP2_B2, S4_FP2_B3, S4_FP2_B4]
private def S4_FP2_MList : List Mon4 := matToM S4_FP2_Ms

private theorem S4_FP2_meta_ok :
    (decide (0 < S4_FP2_den) && decide (0 < S4_FP2_W) &&
      (S4_FP2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FP2_Ms.length = 5) && decide (S4_FP2_Bs.length = 5) &&
      sqMatOK 5 S4_FP2_Ms && symMat 5 S4_FP2_Ms &&
      rowBatchOK S4_FP2_W S4_FP2_Bs S4_FP2_dk 0 S4_FP2_Ms S4_FP2_Bs) = true := by decide +kernel

private lemma S4_FP2_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S4_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP2_den : ℝ) * w a * w b :=
  fBlock_psd S4_FP2_meta_ok w

noncomputable def S4_FP2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S4_FP2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FP2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FP2_sym (a b : ℝ) :
    S4_FP2_val a b = S4_FP2_val b a := by
  have hm := S4_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FP2_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S4_FP2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S4_FP2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FP2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FP2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FP2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FP2_evalM (u v t : ℝ) :
    (S4_FP2_sc : ℝ) * evalM u v t S4_FP2_MList =
      (S4_Cbase : ℝ) * S4_FP2_val u v := by
  have hm := S4_FP2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FP2_MList]
  rw [evalM_matToM u v t S4_FP2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FP2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FP2_sc : ℝ) * (S4_FP2_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FP2_sc S4_FP2_den S4_Cbase; norm_num
  dsimp [S4_FP2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FP2_sc : ℝ) * ((((S4_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FP2_sc : ℝ) * (S4_FP2_den : ℝ) *
          ((((S4_FP2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FP3_den : ℤ := 9223372036854775808
private def S4_FP3_W : ℤ := 18014398509481984
private def S4_FP3_sc : ℤ := 33128172000
private def S4_FP3_dk : List ℤ := [7871259410484379516928, 190623213662827315200, 4922397892209218158592, 29842319722210656256]
private def S4_FP3_M0 : List ℤ := [30032928110625612, -10941676308286682, 100414930692560720, 59862259191814208]
private def S4_FP3_M1 : List ℤ := [-10941676308286682, 4720783992035735, -55969677894347136, -42796281473334520]
private def S4_FP3_M2 : List ℤ := [100414930692560720, -55969677894347136, 871007970738308096, 779919852525763584]
private def S4_FP3_M3 : List ℤ := [59862259191814208, -42796281473334520, 779919852525763584, 747436210672125952]
private def S4_FP3_B0 : List ℤ := [262144]
private def S4_FP3_B1 : List ℤ := [-95526, 262144]
private def S4_FP3_B2 : List ℤ := [876665, -6985885, 262144]
private def S4_FP3_B3 : List ℤ := [522623, -7564139, 287120, 262144]
private def S4_FP3_Ms : List (List ℤ) := [S4_FP3_M0, S4_FP3_M1, S4_FP3_M2, S4_FP3_M3]
private def S4_FP3_Bs : List (List ℤ) := [S4_FP3_B0, S4_FP3_B1, S4_FP3_B2, S4_FP3_B3]
private def S4_FP3_MList : List Mon4 := matToM S4_FP3_Ms

private theorem S4_FP3_meta_ok :
    (decide (0 < S4_FP3_den) && decide (0 < S4_FP3_W) &&
      (S4_FP3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FP3_Ms.length = 4) && decide (S4_FP3_Bs.length = 4) &&
      sqMatOK 4 S4_FP3_Ms && symMat 4 S4_FP3_Ms &&
      rowBatchOK S4_FP3_W S4_FP3_Bs S4_FP3_dk 0 S4_FP3_Ms S4_FP3_Bs) = true := by decide +kernel

private lemma S4_FP3_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S4_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP3_den : ℝ) * w a * w b :=
  fBlock_psd S4_FP3_meta_ok w

noncomputable def S4_FP3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S4_FP3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FP3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FP3_sym (a b : ℝ) :
    S4_FP3_val a b = S4_FP3_val b a := by
  have hm := S4_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FP3_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S4_FP3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S4_FP3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FP3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FP3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FP3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FP3_evalM (u v t : ℝ) :
    (S4_FP3_sc : ℝ) * evalM u v t S4_FP3_MList =
      (S4_Cbase : ℝ) * S4_FP3_val u v := by
  have hm := S4_FP3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FP3_MList]
  rw [evalM_matToM u v t S4_FP3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FP3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FP3_sc : ℝ) * (S4_FP3_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FP3_sc S4_FP3_den S4_Cbase; norm_num
  dsimp [S4_FP3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FP3_sc : ℝ) * ((((S4_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FP3_sc : ℝ) * (S4_FP3_den : ℝ) *
          ((((S4_FP3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FP4_den : ℤ := 2305843009213693952
private def S4_FP4_W : ℤ := 4398046511104
private def S4_FP4_sc : ℤ := 132512688000
private def S4_FP4_dk : List ℤ := [7248488186828184576, 2980948632463245312, 355367052095913984]
private def S4_FP4_M0 : List ℤ := [444026699165787, -2377536092535045, -3904750915584900]
private def S4_FP4_M1 : List ℤ := [-2377536092535045, 12960493388018896, 21273170397622936]
private def S4_FP4_M2 : List ℤ := [-3904750915584900, 21273170397622936, 34945661759855192]
private def S4_FP4_B0 : List ℤ := [16384]
private def S4_FP4_B1 : List ℤ := [-88048, 16384]
private def S4_FP4_B2 : List ℤ := [-144606, 26020, 16384]
private def S4_FP4_Ms : List (List ℤ) := [S4_FP4_M0, S4_FP4_M1, S4_FP4_M2]
private def S4_FP4_Bs : List (List ℤ) := [S4_FP4_B0, S4_FP4_B1, S4_FP4_B2]
private def S4_FP4_MList : List Mon4 := matToM S4_FP4_Ms

private theorem S4_FP4_meta_ok :
    (decide (0 < S4_FP4_den) && decide (0 < S4_FP4_W) &&
      (S4_FP4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FP4_Ms.length = 3) && decide (S4_FP4_Bs.length = 3) &&
      sqMatOK 3 S4_FP4_Ms && symMat 3 S4_FP4_Ms &&
      rowBatchOK S4_FP4_W S4_FP4_Bs S4_FP4_dk 0 S4_FP4_Ms S4_FP4_Bs) = true := by decide +kernel

private lemma S4_FP4_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S4_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP4_den : ℝ) * w a * w b :=
  fBlock_psd S4_FP4_meta_ok w

noncomputable def S4_FP4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S4_FP4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FP4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FP4_sym (a b : ℝ) :
    S4_FP4_val a b = S4_FP4_val b a := by
  have hm := S4_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FP4_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S4_FP4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S4_FP4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FP4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FP4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FP4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FP4_evalM (u v t : ℝ) :
    (S4_FP4_sc : ℝ) * evalM u v t S4_FP4_MList =
      (S4_Cbase : ℝ) * S4_FP4_val u v := by
  have hm := S4_FP4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FP4_MList]
  rw [evalM_matToM u v t S4_FP4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FP4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FP4_sc : ℝ) * (S4_FP4_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FP4_sc S4_FP4_den S4_Cbase; norm_num
  dsimp [S4_FP4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FP4_sc : ℝ) * ((((S4_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FP4_sc : ℝ) * (S4_FP4_den : ℝ) *
          ((((S4_FP4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FP5_den : ℤ := 18446744073709551616
private def S4_FP5_W : ℤ := 4398046511104
private def S4_FP5_sc : ℤ := 16564086000
private def S4_FP5_dk : List ℤ := [1008144784017495040, 220988083297313488896]
private def S4_FP5_M0 : List ℤ := [74444995266727, -481187506727028]
private def S4_FP5_M1 : List ℤ := [-481187506727028, 17263881261984204]
private def S4_FP5_B0 : List ℤ := [16384]
private def S4_FP5_B1 : List ℤ := [-128124, 16384]
private def S4_FP5_Ms : List (List ℤ) := [S4_FP5_M0, S4_FP5_M1]
private def S4_FP5_Bs : List (List ℤ) := [S4_FP5_B0, S4_FP5_B1]
private def S4_FP5_MList : List Mon4 := matToM S4_FP5_Ms

private theorem S4_FP5_meta_ok :
    (decide (0 < S4_FP5_den) && decide (0 < S4_FP5_W) &&
      (S4_FP5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FP5_Ms.length = 2) && decide (S4_FP5_Bs.length = 2) &&
      sqMatOK 2 S4_FP5_Ms && symMat 2 S4_FP5_Ms &&
      rowBatchOK S4_FP5_W S4_FP5_Bs S4_FP5_dk 0 S4_FP5_Ms S4_FP5_Bs) = true := by decide +kernel

private lemma S4_FP5_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S4_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP5_den : ℝ) * w a * w b :=
  fBlock_psd S4_FP5_meta_ok w

noncomputable def S4_FP5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S4_FP5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FP5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FP5_sym (a b : ℝ) :
    S4_FP5_val a b = S4_FP5_val b a := by
  have hm := S4_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FP5_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S4_FP5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S4_FP5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FP5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FP5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FP5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FP5_evalM (u v t : ℝ) :
    (S4_FP5_sc : ℝ) * evalM u v t S4_FP5_MList =
      (S4_Cbase : ℝ) * S4_FP5_val u v := by
  have hm := S4_FP5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FP5_MList]
  rw [evalM_matToM u v t S4_FP5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FP5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FP5_sc : ℝ) * (S4_FP5_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FP5_sc S4_FP5_den S4_Cbase; norm_num
  dsimp [S4_FP5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FP5_sc : ℝ) * ((((S4_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FP5_sc : ℝ) * (S4_FP5_den : ℝ) *
          ((((S4_FP5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FP6_den : ℤ := 9223372036854775808
private def S4_FP6_W : ℤ := 4398046511104
private def S4_FP6_sc : ℤ := 33128172000
private def S4_FP6_dk : List ℤ := [393815517475645952]
private def S4_FP6_M0 : List ℤ := [30492952068599]
private def S4_FP6_B0 : List ℤ := [16384]
private def S4_FP6_Ms : List (List ℤ) := [S4_FP6_M0]
private def S4_FP6_Bs : List (List ℤ) := [S4_FP6_B0]
private def S4_FP6_MList : List Mon4 := matToM S4_FP6_Ms

private theorem S4_FP6_meta_ok :
    (decide (0 < S4_FP6_den) && decide (0 < S4_FP6_W) &&
      (S4_FP6_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FP6_Ms.length = 1) && decide (S4_FP6_Bs.length = 1) &&
      sqMatOK 1 S4_FP6_Ms && symMat 1 S4_FP6_Ms &&
      rowBatchOK S4_FP6_W S4_FP6_Bs S4_FP6_dk 0 S4_FP6_Ms S4_FP6_Bs) = true := by decide +kernel

private lemma S4_FP6_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S4_FP6_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP6_den : ℝ) * w a * w b :=
  fBlock_psd S4_FP6_meta_ok w

noncomputable def S4_FP6_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S4_FP6_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FP6_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FP6_sym (a b : ℝ) :
    S4_FP6_val a b = S4_FP6_val b a := by
  have hm := S4_FP6_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FP6_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S4_FP6_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S4_FP6_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FP6_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FP6_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FP6_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FP6_evalM (u v t : ℝ) :
    (S4_FP6_sc : ℝ) * evalM u v t S4_FP6_MList =
      (S4_Cbase : ℝ) * S4_FP6_val u v := by
  have hm := S4_FP6_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FP6_MList]
  rw [evalM_matToM u v t S4_FP6_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FP6_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FP6_sc : ℝ) * (S4_FP6_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FP6_sc S4_FP6_den S4_Cbase; norm_num
  dsimp [S4_FP6_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FP6_sc : ℝ) * ((((S4_FP6_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FP6_sc : ℝ) * (S4_FP6_den : ℝ) *
          ((((S4_FP6_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FP6_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FR0_den : ℤ := 4611686018427387904
private def S4_FR0_W : ℤ := 18014398509481984
private def S4_FR0_sc : ℤ := 66256344000
private def S4_FR0_dk : List ℤ := [2150959584964942757888, 3025138553177570803712, 1410703562725929254912, 6425591828206059520, 10103149143313612800, 10294161020104474624, 5057236707187884032]
private def S4_FR0_M0 : List ℤ := [8208487827448551, 25158337543404948, 5052116566973039, 23272051487287052, -9094476512839608, -45188611773441768, -25172220808084788]
private def S4_FR0_M1 : List ℤ := [25158337543404948, 88681780131549360, -55028709975055760, 66061142662966536, 67957808830593688, -49823170871728288, -99720338311295344]
private def S4_FR0_M2 : List ℤ := [5052116566973039, -55028709975055760, 439427012087051264, 47782939402656328, -598625716268558592, -577934414290553600, 123166334056370688]
private def S4_FR0_M3 : List ℤ := [23272051487287052, 66061142662966536, 47782939402656328, 68687785441771488, -71269317643869232, -170510071852000192, -60876501240487352]
private def S4_FR0_M4 : List ℤ := [-9094476512839608, 67957808830593688, -598625716268558592, -71269317643869232, 816148630766840448, 797815769518244736, -160568564929156544]
private def S4_FR0_M5 : List ℤ := [-45188611773441768, -49823170871728288, -577934414290553600, -170510071852000192, 797815769518244736, 942762575028093440, -36016754741414372]
private def S4_FR0_M6 : List ℤ := [-25172220808084788, -99720338311295344, 123166334056370688, -60876501240487352, -160568564929156544, -36016754741414372, 121441561033443088]
private def S4_FR0_B0 : List ℤ := [262144]
private def S4_FR0_B1 : List ℤ := [803766, 262144]
private def S4_FR0_B2 : List ℤ := [161406, -1601922, 262144]
private def S4_FR0_B3 : List ℤ := [743502, -120256, 53785, 262144]
private def S4_FR0_B4 : List ℤ := [-290553, 2177174, -357868, -13533, 262144]
private def S4_FR0_B5 : List ℤ := [-1443699, 2015619, -384404, -227578, 168448, 262144]
private def S4_FR0_B6 : List ℤ := [-804209, -512004, 45381, -137819, -24820, 90745, 262144]
private def S4_FR0_Ms : List (List ℤ) := [S4_FR0_M0, S4_FR0_M1, S4_FR0_M2, S4_FR0_M3, S4_FR0_M4, S4_FR0_M5, S4_FR0_M6]
private def S4_FR0_Bs : List (List ℤ) := [S4_FR0_B0, S4_FR0_B1, S4_FR0_B2, S4_FR0_B3, S4_FR0_B4, S4_FR0_B5, S4_FR0_B6]
private def S4_FR0_MList : List Mon4 := matToM S4_FR0_Ms

private theorem S4_FR0_meta_ok :
    (decide (0 < S4_FR0_den) && decide (0 < S4_FR0_W) &&
      (S4_FR0_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FR0_Ms.length = 7) && decide (S4_FR0_Bs.length = 7) &&
      sqMatOK 7 S4_FR0_Ms && symMat 7 S4_FR0_Ms &&
      rowBatchOK S4_FR0_W S4_FR0_Bs S4_FR0_dk 0 S4_FR0_Ms S4_FR0_Bs) = true := by decide +kernel

private lemma S4_FR0_psd (w : Fin 7 → ℝ) :
    0 ≤ ∑ a : Fin 7, ∑ b : Fin 7,
      (((S4_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR0_den : ℝ) * w a * w b :=
  fBlock_psd S4_FR0_meta_ok w

noncomputable def S4_FR0_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    (((S4_FR0_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FR0_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FR0_sym (a b : ℝ) :
    S4_FR0_val a b = S4_FR0_val b a := by
  have hm := S4_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FR0_Ms.length = 7 := hm.1.1.1.1.2
  have hsq : sqMatOK 7 S4_FR0_Ms = true := hm.1.1.2
  have hsym := symMat_sound 7 S4_FR0_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FR0_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FR0_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FR0_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FR0_evalM (u v t : ℝ) :
    (S4_FR0_sc : ℝ) * evalM u v t S4_FR0_MList =
      (S4_Cbase : ℝ) * S4_FR0_val u v := by
  have hm := S4_FR0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FR0_MList]
  rw [evalM_matToM u v t S4_FR0_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FR0_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FR0_sc : ℝ) * (S4_FR0_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FR0_sc S4_FR0_den S4_Cbase; norm_num
  dsimp [S4_FR0_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FR0_sc : ℝ) * ((((S4_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FR0_sc : ℝ) * (S4_FR0_den : ℝ) *
          ((((S4_FR0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR0_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FR1_den : ℤ := 4611686018427387904
private def S4_FR1_W : ℤ := 73786976294838206464
private def S4_FR1_sc : ℤ := 66256344000
private def S4_FR1_dk : List ℤ := [711285183462622829215744, 1291553205941024468238336, 1245725172389573604409344, 753795847288304697344, 580355769113788809216, 100350817707373887488]
private def S4_FR1_M0 : List ℤ := [169586830957365632, -4656004168790233, 101907933536863168, 31761039702554400, -348981127679196352, -283643249725246080]
private def S4_FR1_M1 : List ℤ := [-4656004168790233, 308061341340101824, 280386472943464000, -264350747044634496, -698490912885893760, -288531795106389184]
private def S4_FR1_M2 : List ℤ := [101907933536863168, 280386472943464000, 618673984100162432, 362358931775589184, -401554263706301248, -390739319918704576]
private def S4_FR1_M3 : List ℤ := [31761039702554400, -264350747044634496, 362358931775589184, 1386109949686075648, 1446377342544286720, 303477089099568320]
private def S4_FR1_M4 : List ℤ := [-348981127679196352, -698490912885893760, -401554263706301248, 1446377342544286720, 3057225505176186368, 1346075760848181248]
private def S4_FR1_M5 : List ℤ := [-283643249725246080, -288531795106389184, -390739319918704576, 303477089099568320, 1346075760848181248, 768897715610805760]
private def S4_FR1_B0 : List ℤ := [4194304]
private def S4_FR1_B1 : List ℤ := [-115157, 4194304]
private def S4_FR1_B2 : List ℤ := [2520485, 3857242, 4194304]
private def S4_FR1_B3 : List ℤ := [785544, -3588832, 8269556, 4194304]
private def S4_FR1_B4 : List ℤ := [-8631335, -9644621, 6486670, 6031055, 4194304]
private def S4_FR1_B5 : List ℤ := [-7015336, -4036152, 737412, 2432463, 2886997, 4194304]
private def S4_FR1_Ms : List (List ℤ) := [S4_FR1_M0, S4_FR1_M1, S4_FR1_M2, S4_FR1_M3, S4_FR1_M4, S4_FR1_M5]
private def S4_FR1_Bs : List (List ℤ) := [S4_FR1_B0, S4_FR1_B1, S4_FR1_B2, S4_FR1_B3, S4_FR1_B4, S4_FR1_B5]
private def S4_FR1_MList : List Mon4 := matToM S4_FR1_Ms

private theorem S4_FR1_meta_ok :
    (decide (0 < S4_FR1_den) && decide (0 < S4_FR1_W) &&
      (S4_FR1_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FR1_Ms.length = 6) && decide (S4_FR1_Bs.length = 6) &&
      sqMatOK 6 S4_FR1_Ms && symMat 6 S4_FR1_Ms &&
      rowBatchOK S4_FR1_W S4_FR1_Bs S4_FR1_dk 0 S4_FR1_Ms S4_FR1_Bs) = true := by decide +kernel

private lemma S4_FR1_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((S4_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR1_den : ℝ) * w a * w b :=
  fBlock_psd S4_FR1_meta_ok w

noncomputable def S4_FR1_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (((S4_FR1_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FR1_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FR1_sym (a b : ℝ) :
    S4_FR1_val a b = S4_FR1_val b a := by
  have hm := S4_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FR1_Ms.length = 6 := hm.1.1.1.1.2
  have hsq : sqMatOK 6 S4_FR1_Ms = true := hm.1.1.2
  have hsym := symMat_sound 6 S4_FR1_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FR1_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FR1_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FR1_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FR1_evalM (u v t : ℝ) :
    (S4_FR1_sc : ℝ) * evalM u v t S4_FR1_MList =
      (S4_Cbase : ℝ) * S4_FR1_val u v := by
  have hm := S4_FR1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FR1_MList]
  rw [evalM_matToM u v t S4_FR1_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FR1_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FR1_sc : ℝ) * (S4_FR1_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FR1_sc S4_FR1_den S4_Cbase; norm_num
  dsimp [S4_FR1_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FR1_sc : ℝ) * ((((S4_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FR1_sc : ℝ) * (S4_FR1_den : ℝ) *
          ((((S4_FR1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR1_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FR2_den : ℤ := 9223372036854775808
private def S4_FR2_W : ℤ := 18014398509481984
private def S4_FR2_sc : ℤ := 33128172000
private def S4_FR2_dk : List ℤ := [43152281532486318555136, 6125382733316245946368, 18814596046357438398464, 623246441483125915648, 37206086069916794880]
private def S4_FR2_M0 : List ℤ := [164619346727881536, -17377180048932476, -100432404766435936, -94246329185504720, -94604481091041920]
private def S4_FR2_M1 : List ℤ := [-17377180048932476, 25207340163747980, 5138847361212925, -222397334013972544, -211161960850633152]
private def S4_FR2_M2 : List ℤ := [-100432404766435936, 5138847361212925, 134330842546858720, 157999332962732576, 34062853511941032]
private def S4_FR2_M3 : List ℤ := [-94246329185504720, -222397334013972544, 157999332962732576, 2396403084099342848, 2207026730534560512]
private def S4_FR2_M4 : List ℤ := [-94604481091041920, -211161960850633152, 34062853511941032, 2207026730534560512, 2228980440825143552]
private def S4_FR2_B0 : List ℤ := [262144]
private def S4_FR2_B1 : List ℤ := [-27673, 262144]
private def S4_FR2_B2 : List ℤ := [-159937, -61290, 262144]
private def S4_FR2_B3 : List ℤ := [-150086, -2606648, 168651, 262144]
private def S4_FR2_B4 : List ℤ := [-150656, -2481025, -275257, 257756, 262144]
private def S4_FR2_Ms : List (List ℤ) := [S4_FR2_M0, S4_FR2_M1, S4_FR2_M2, S4_FR2_M3, S4_FR2_M4]
private def S4_FR2_Bs : List (List ℤ) := [S4_FR2_B0, S4_FR2_B1, S4_FR2_B2, S4_FR2_B3, S4_FR2_B4]
private def S4_FR2_MList : List Mon4 := matToM S4_FR2_Ms

private theorem S4_FR2_meta_ok :
    (decide (0 < S4_FR2_den) && decide (0 < S4_FR2_W) &&
      (S4_FR2_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FR2_Ms.length = 5) && decide (S4_FR2_Bs.length = 5) &&
      sqMatOK 5 S4_FR2_Ms && symMat 5 S4_FR2_Ms &&
      rowBatchOK S4_FR2_W S4_FR2_Bs S4_FR2_dk 0 S4_FR2_Ms S4_FR2_Bs) = true := by decide +kernel

private lemma S4_FR2_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((S4_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR2_den : ℝ) * w a * w b :=
  fBlock_psd S4_FR2_meta_ok w

noncomputable def S4_FR2_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (((S4_FR2_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FR2_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FR2_sym (a b : ℝ) :
    S4_FR2_val a b = S4_FR2_val b a := by
  have hm := S4_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FR2_Ms.length = 5 := hm.1.1.1.1.2
  have hsq : sqMatOK 5 S4_FR2_Ms = true := hm.1.1.2
  have hsym := symMat_sound 5 S4_FR2_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FR2_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FR2_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FR2_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FR2_evalM (u v t : ℝ) :
    (S4_FR2_sc : ℝ) * evalM u v t S4_FR2_MList =
      (S4_Cbase : ℝ) * S4_FR2_val u v := by
  have hm := S4_FR2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FR2_MList]
  rw [evalM_matToM u v t S4_FR2_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FR2_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FR2_sc : ℝ) * (S4_FR2_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FR2_sc S4_FR2_den S4_Cbase; norm_num
  dsimp [S4_FR2_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FR2_sc : ℝ) * ((((S4_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FR2_sc : ℝ) * (S4_FR2_den : ℝ) *
          ((((S4_FR2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR2_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FR3_den : ℤ := 9223372036854775808
private def S4_FR3_W : ℤ := 18014398509481984
private def S4_FR3_sc : ℤ := 33128172000
private def S4_FR3_dk : List ℤ := [5375693905711836692480, 22144124096013271040, 87136822452224910163968, 15985489303266394112]
private def S4_FR3_M0 : List ℤ := [20513101203381720, -7337029450643199, 59715280694353776, 31204741357625292]
private def S4_FR3_M1 : List ℤ := [-7337029450643199, 2716029869568927, -13740949239157534, -4660418612494301]
private def S4_FR3_M2 : List ℤ := [59715280694353776, -13740949239157534, 1194473109473633792, 960311749948743424]
private def S4_FR3_M3 : List ℤ := [31204741357625292, -4660418612494301, 960311749948743424, 788246033298489472]
private def S4_FR3_B0 : List ℤ := [262144]
private def S4_FR3_B1 : List ℤ := [-93792, 262144]
private def S4_FR3_B2 : List ℤ := [763362, 23660842, 262144]
private def S4_FR3_B3 : List ℤ := [398902, 20184558, 222693, 262144]
private def S4_FR3_Ms : List (List ℤ) := [S4_FR3_M0, S4_FR3_M1, S4_FR3_M2, S4_FR3_M3]
private def S4_FR3_Bs : List (List ℤ) := [S4_FR3_B0, S4_FR3_B1, S4_FR3_B2, S4_FR3_B3]
private def S4_FR3_MList : List Mon4 := matToM S4_FR3_Ms

private theorem S4_FR3_meta_ok :
    (decide (0 < S4_FR3_den) && decide (0 < S4_FR3_W) &&
      (S4_FR3_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FR3_Ms.length = 4) && decide (S4_FR3_Bs.length = 4) &&
      sqMatOK 4 S4_FR3_Ms && symMat 4 S4_FR3_Ms &&
      rowBatchOK S4_FR3_W S4_FR3_Bs S4_FR3_dk 0 S4_FR3_Ms S4_FR3_Bs) = true := by decide +kernel

private lemma S4_FR3_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((S4_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR3_den : ℝ) * w a * w b :=
  fBlock_psd S4_FR3_meta_ok w

noncomputable def S4_FR3_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (((S4_FR3_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FR3_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FR3_sym (a b : ℝ) :
    S4_FR3_val a b = S4_FR3_val b a := by
  have hm := S4_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FR3_Ms.length = 4 := hm.1.1.1.1.2
  have hsq : sqMatOK 4 S4_FR3_Ms = true := hm.1.1.2
  have hsym := symMat_sound 4 S4_FR3_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FR3_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FR3_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FR3_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FR3_evalM (u v t : ℝ) :
    (S4_FR3_sc : ℝ) * evalM u v t S4_FR3_MList =
      (S4_Cbase : ℝ) * S4_FR3_val u v := by
  have hm := S4_FR3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FR3_MList]
  rw [evalM_matToM u v t S4_FR3_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FR3_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FR3_sc : ℝ) * (S4_FR3_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FR3_sc S4_FR3_den S4_Cbase; norm_num
  dsimp [S4_FR3_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FR3_sc : ℝ) * ((((S4_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FR3_sc : ℝ) * (S4_FR3_den : ℝ) *
          ((((S4_FR3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR3_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FR4_den : ℤ := 18446744073709551616
private def S4_FR4_W : ℤ := 4398046511104
private def S4_FR4_sc : ℤ := 16564086000
private def S4_FR4_dk : List ℤ := [82102489907362758656, 25867428253506469888, 2381350024874295296]
private def S4_FR4_M0 : List ℤ := [5024051020861531, -28141372110504400, -40637797527152400]
private def S4_FR4_M1 : List ℤ := [-28141372110504400, 159627051146332672, 230422773325035648]
private def S4_FR4_M2 : List ℤ := [-40637797527152400, 230422773325035648, 332805088189438464]
private def S4_FR4_B0 : List ℤ := [16384]
private def S4_FR4_B1 : List ℤ := [-92009, 16384]
private def S4_FR4_B2 : List ℤ := [-132866, 22939, 16384]
private def S4_FR4_Ms : List (List ℤ) := [S4_FR4_M0, S4_FR4_M1, S4_FR4_M2]
private def S4_FR4_Bs : List (List ℤ) := [S4_FR4_B0, S4_FR4_B1, S4_FR4_B2]
private def S4_FR4_MList : List Mon4 := matToM S4_FR4_Ms

private theorem S4_FR4_meta_ok :
    (decide (0 < S4_FR4_den) && decide (0 < S4_FR4_W) &&
      (S4_FR4_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FR4_Ms.length = 3) && decide (S4_FR4_Bs.length = 3) &&
      sqMatOK 3 S4_FR4_Ms && symMat 3 S4_FR4_Ms &&
      rowBatchOK S4_FR4_W S4_FR4_Bs S4_FR4_dk 0 S4_FR4_Ms S4_FR4_Bs) = true := by decide +kernel

private lemma S4_FR4_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((S4_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR4_den : ℝ) * w a * w b :=
  fBlock_psd S4_FR4_meta_ok w

noncomputable def S4_FR4_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((S4_FR4_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FR4_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FR4_sym (a b : ℝ) :
    S4_FR4_val a b = S4_FR4_val b a := by
  have hm := S4_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FR4_Ms.length = 3 := hm.1.1.1.1.2
  have hsq : sqMatOK 3 S4_FR4_Ms = true := hm.1.1.2
  have hsym := symMat_sound 3 S4_FR4_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FR4_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FR4_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FR4_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FR4_evalM (u v t : ℝ) :
    (S4_FR4_sc : ℝ) * evalM u v t S4_FR4_MList =
      (S4_Cbase : ℝ) * S4_FR4_val u v := by
  have hm := S4_FR4_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FR4_MList]
  rw [evalM_matToM u v t S4_FR4_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FR4_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FR4_sc : ℝ) * (S4_FR4_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FR4_sc S4_FR4_den S4_Cbase; norm_num
  dsimp [S4_FR4_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FR4_sc : ℝ) * ((((S4_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FR4_sc : ℝ) * (S4_FR4_den : ℝ) *
          ((((S4_FR4_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR4_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FR5_den : ℤ := 18446744073709551616
private def S4_FR5_W : ℤ := 4398046511104
private def S4_FR5_sc : ℤ := 16564086000
private def S4_FR5_dk : List ℤ := [1654787647665001472, 340055670261721333760]
private def S4_FR5_M0 : List ℤ := [113912943487400, -1517447936622197]
private def S4_FR5_M1 : List ℤ := [-1517447936622197, 43566710863314464]
private def S4_FR5_B0 : List ℤ := [16384]
private def S4_FR5_B1 : List ℤ := [-246157, 16384]
private def S4_FR5_Ms : List (List ℤ) := [S4_FR5_M0, S4_FR5_M1]
private def S4_FR5_Bs : List (List ℤ) := [S4_FR5_B0, S4_FR5_B1]
private def S4_FR5_MList : List Mon4 := matToM S4_FR5_Ms

private theorem S4_FR5_meta_ok :
    (decide (0 < S4_FR5_den) && decide (0 < S4_FR5_W) &&
      (S4_FR5_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FR5_Ms.length = 2) && decide (S4_FR5_Bs.length = 2) &&
      sqMatOK 2 S4_FR5_Ms && symMat 2 S4_FR5_Ms &&
      rowBatchOK S4_FR5_W S4_FR5_Bs S4_FR5_dk 0 S4_FR5_Ms S4_FR5_Bs) = true := by decide +kernel

private lemma S4_FR5_psd (w : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (((S4_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR5_den : ℝ) * w a * w b :=
  fBlock_psd S4_FR5_meta_ok w

noncomputable def S4_FR5_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (((S4_FR5_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FR5_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FR5_sym (a b : ℝ) :
    S4_FR5_val a b = S4_FR5_val b a := by
  have hm := S4_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FR5_Ms.length = 2 := hm.1.1.1.1.2
  have hsq : sqMatOK 2 S4_FR5_Ms = true := hm.1.1.2
  have hsym := symMat_sound 2 S4_FR5_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FR5_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FR5_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FR5_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FR5_evalM (u v t : ℝ) :
    (S4_FR5_sc : ℝ) * evalM u v t S4_FR5_MList =
      (S4_Cbase : ℝ) * S4_FR5_val u v := by
  have hm := S4_FR5_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FR5_MList]
  rw [evalM_matToM u v t S4_FR5_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FR5_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FR5_sc : ℝ) * (S4_FR5_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FR5_sc S4_FR5_den S4_Cbase; norm_num
  dsimp [S4_FR5_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FR5_sc : ℝ) * ((((S4_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FR5_sc : ℝ) * (S4_FR5_den : ℝ) *
          ((((S4_FR5_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR5_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_FR6_den : ℤ := 18446744073709551616
private def S4_FR6_W : ℤ := 4398046511104
private def S4_FR6_sc : ℤ := 16564086000
private def S4_FR6_dk : List ℤ := [787625278733095936]
private def S4_FR6_M0 : List ℤ := [60985552805521]
private def S4_FR6_B0 : List ℤ := [16384]
private def S4_FR6_Ms : List (List ℤ) := [S4_FR6_M0]
private def S4_FR6_Bs : List (List ℤ) := [S4_FR6_B0]
private def S4_FR6_MList : List Mon4 := matToM S4_FR6_Ms

private theorem S4_FR6_meta_ok :
    (decide (0 < S4_FR6_den) && decide (0 < S4_FR6_W) &&
      (S4_FR6_dk.all fun x => decide (x ≥ 0)) &&
      decide (S4_FR6_Ms.length = 1) && decide (S4_FR6_Bs.length = 1) &&
      sqMatOK 1 S4_FR6_Ms && symMat 1 S4_FR6_Ms &&
      rowBatchOK S4_FR6_W S4_FR6_Bs S4_FR6_dk 0 S4_FR6_Ms S4_FR6_Bs) = true := by decide +kernel

private lemma S4_FR6_psd (w : Fin 1 → ℝ) :
    0 ≤ ∑ a : Fin 1, ∑ b : Fin 1,
      (((S4_FR6_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR6_den : ℝ) * w a * w b :=
  fBlock_psd S4_FR6_meta_ok w

noncomputable def S4_FR6_val (a b : ℝ) : ℝ :=
  ∑ i : Fin 1, ∑ j : Fin 1,
    (((S4_FR6_Ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (S4_FR6_den : ℝ) * a ^ i.val * b ^ j.val

private lemma S4_FR6_sym (a b : ℝ) :
    S4_FR6_val a b = S4_FR6_val b a := by
  have hm := S4_FR6_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmL : S4_FR6_Ms.length = 1 := hm.1.1.1.1.2
  have hsq : sqMatOK 1 S4_FR6_Ms = true := hm.1.1.2
  have hsym := symMat_sound 1 S4_FR6_Ms (by rw [hmL]) (by rw [hmL]; exact hsq) hm.1.2
  dsimp [S4_FR6_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have heq : ((S4_FR6_Ms.getD i.val []).getD j.val 0 : ℝ) =
      ((S4_FR6_Ms.getD j.val []).getD i.val 0 : ℝ) := by
    exact_mod_cast hsym i.val j.val (by rw [hmL]; exact i.isLt) (by rw [hmL]; exact j.isLt)
  rw [heq]; ring

private lemma S4_FR6_evalM (u v t : ℝ) :
    (S4_FR6_sc : ℝ) * evalM u v t S4_FR6_MList =
      (S4_Cbase : ℝ) * S4_FR6_val u v := by
  have hm := S4_FR6_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  dsimp only [S4_FR6_MList]
  rw [evalM_matToM u v t S4_FR6_Ms hm.1.1.1.1.2 hm.1.1.2]
  have hden : (0 : ℝ) < (S4_FR6_den : ℝ) := by exact_mod_cast hm.1.1.1.1.1.1.1
  have hsc : (S4_FR6_sc : ℝ) * (S4_FR6_den : ℝ) = (S4_Cbase : ℝ) := by
    unfold S4_FR6_sc S4_FR6_den S4_Cbase; norm_num
  dsimp [S4_FR6_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc (S4_FR6_sc : ℝ) * ((((S4_FR6_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val)
      = (S4_FR6_sc : ℝ) * (S4_FR6_den : ℝ) *
          ((((S4_FR6_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (S4_FR6_den : ℝ) * u ^ a.val * v ^ b.val) := by
          field_simp [hden.ne']
    _ = _ := by rw [hsc, mul_assoc]

private def S4_P_base_0 : List Mon4 := [⟨0, 0, 0, 1035671935691785184063964000⟩, ⟨0, 0, 1, 12382094787570104076213426000⟩, ⟨0, 0, 2, 12352180898428210566846504000⟩, ⟨0, 0, 3, 3955081766372408028434616000⟩, ⟨0, 0, 4, 422224935077823777434304000⟩, ⟨0, 0, 5, 19729812861882543464352000⟩, ⟨0, 0, 6, 32325624349321711072896000⟩, ⟨0, 1, 0, 7068512962993139002111536000⟩, ⟨0, 1, 1, 132096934168537310191296000⟩, ⟨0, 1, 2, 704066902622962723994688000⟩, ⟨0, 1, 3, -1290502313965943500093056000⟩, ⟨0, 1, 4, -2520429587510684377207680000⟩]
private def S4_P_base_1 : List Mon4 := [⟨0, 1, 5, -127526899896833125062528000⟩, ⟨0, 2, 0, 15167960669017123518116412000⟩, ⟨0, 2, 1, 92443958071994551749804000⟩, ⟨0, 2, 2, -476576655597129423687120000⟩, ⟨0, 2, 3, 13330914647482275789745800000⟩, ⟨0, 2, 4, -4090943881832946963080256000⟩, ⟨0, 3, 0, 277117286186833535398032000⟩, ⟨0, 3, 1, -3576753108695647524692664000⟩, ⟨0, 3, 2, -5899357722543658227283968000⟩, ⟨0, 3, 3, 7773100250388966892342944000⟩, ⟨0, 4, 0, -24039096135028992055038924000⟩, ⟨0, 4, 1, -18349319617447946083369182000⟩]
private def S4_P_base_2 : List Mon4 := [⟨0, 4, 2, -11205561220252767995319000000⟩, ⟨0, 5, 0, -37296676560238587143145648000⟩, ⟨0, 5, 1, -17648550687405996655616088000⟩, ⟨0, 6, 0, -10045463633069325944687820000⟩, ⟨1, 0, 0, 7068512962993139002111536000⟩, ⟨1, 0, 1, 132096934168537310191296000⟩, ⟨1, 0, 2, 704066902622962723994688000⟩, ⟨1, 0, 3, -1290502313965943500093056000⟩, ⟨1, 0, 4, -2520429587510684377207680000⟩, ⟨1, 0, 5, -127526899896833125062528000⟩, ⟨1, 1, 0, -1194255842709568115292354000⟩, ⟨1, 1, 1, 691129610269424390530620000⟩]
private def S4_P_base_3 : List Mon4 := [⟨1, 1, 2, -23553168729207185821454856000⟩, ⟨1, 1, 3, -6782544242405166986782416000⟩, ⟨1, 1, 4, 13640789468911474512697824000⟩, ⟨1, 1, 5, 4381412876580787904723328000⟩, ⟨1, 2, 0, -3594011806871553469558464000⟩, ⟨1, 2, 1, 21576300349922042537364552000⟩, ⟨1, 2, 2, -16144445826470046800905344000⟩, ⟨1, 2, 3, 2505617260897577106040992000⟩, ⟨1, 2, 4, 23189354432852518103808384000⟩, ⟨1, 3, 0, 4823831811731526836452980000⟩, ⟨1, 3, 1, -30609693334867529716320564000⟩, ⟨1, 3, 2, -39446413577942508318108312000⟩]
private def S4_P_base_4 : List Mon4 := [⟨1, 3, 3, 16411933511241527997882144000⟩, ⟨1, 4, 0, 7352069728435936363495944000⟩, ⟨1, 4, 1, -70059247809175552664937816000⟩, ⟨1, 4, 2, -21440360496614138437770720000⟩, ⟨1, 5, 0, -5671129028387177357353890000⟩, ⟨1, 5, 1, -14003468576719551324637704000⟩, ⟨1, 6, 0, -5811038243413090288906536000⟩, ⟨2, 0, 0, 15167960669017123518116412000⟩, ⟨2, 0, 1, 92443958071994551749804000⟩, ⟨2, 0, 2, -476576655597129423687120000⟩, ⟨2, 0, 3, 13330914647482275789745800000⟩, ⟨2, 0, 4, -4090943881832946963080256000⟩]
private def S4_P_base_5 : List Mon4 := [⟨2, 1, 0, -3594011806871553469558464000⟩, ⟨2, 1, 1, 21576300349922042537364552000⟩, ⟨2, 1, 2, -16144445826470046800905344000⟩, ⟨2, 1, 3, 2505617260897577106040992000⟩, ⟨2, 1, 4, 23189354432852518103808384000⟩, ⟨2, 2, 0, 1357454140099653934694664000⟩, ⟨2, 2, 1, 9000668926595916856617408000⟩, ⟨2, 2, 2, -15403016173913094789071856000⟩, ⟨2, 2, 3, 60634489201616473708356792000⟩, ⟨2, 2, 4, 14605511405230028105089344000⟩, ⟨2, 3, 0, -16003983264853228722271656000⟩, ⟨2, 3, 1, -10867107298791652354591992000⟩]
private def S4_P_base_6 : List Mon4 := [⟨2, 3, 2, 896783138890518362779296000⟩, ⟨2, 3, 3, 12026535975181822010073696000⟩, ⟨2, 4, 0, -14263209881273719848597192000⟩, ⟨2, 4, 1, 69713099375690355144350868000⟩, ⟨2, 4, 2, -33250427484681252394012464000⟩, ⟨2, 5, 0, 8971700916304593906953976000⟩, ⟨2, 5, 1, 43521713472510930862331280000⟩, ⟨2, 6, 0, 25099086079095385908410244000⟩, ⟨3, 0, 0, 277117286186833535398032000⟩, ⟨3, 0, 1, -3576753108695647524692664000⟩, ⟨3, 0, 2, -5899357722543658227283968000⟩, ⟨3, 0, 3, 7773100250388966892342944000⟩]
private def S4_P_base_7 : List Mon4 := [⟨3, 1, 0, 4823831811731526836452980000⟩, ⟨3, 1, 1, -30609693334867529716320564000⟩, ⟨3, 1, 2, -39446413577942508318108312000⟩, ⟨3, 1, 3, 16411933511241527997882144000⟩, ⟨3, 2, 0, -16003983264853228722271656000⟩, ⟨3, 2, 1, -10867107298791652354591992000⟩, ⟨3, 2, 2, 896783138890518362779296000⟩, ⟨3, 2, 3, 12026535975181822010073696000⟩, ⟨3, 3, 0, -48569653230904394260676928000⟩, ⟨3, 3, 1, 129516298330227681099651732000⟩, ⟨3, 3, 2, -172461824522176745758782888000⟩, ⟨3, 3, 3, -9557113767362626828920480000⟩]
private def S4_P_base_8 : List Mon4 := [⟨3, 4, 0, -61070946769949537252467944000⟩, ⟨3, 4, 1, 241715678929623559748512656000⟩, ⟨3, 4, 2, -29208095133935761384409376000⟩, ⟨3, 5, 0, 21838947817926695527750140000⟩, ⟨3, 5, 1, 131447232277868232449683344000⟩, ⟨3, 6, 0, 55575426340928046523780656000⟩, ⟨4, 0, 0, -24039096135028992055038924000⟩, ⟨4, 0, 1, -18349319617447946083369182000⟩, ⟨4, 0, 2, -11205561220252767995319000000⟩, ⟨4, 1, 0, 7352069728435936363495944000⟩, ⟨4, 1, 1, -70059247809175552664937816000⟩, ⟨4, 1, 2, -21440360496614138437770720000⟩]
private def S4_P_base_9 : List Mon4 := [⟨4, 2, 0, -14263209881273719848597192000⟩, ⟨4, 2, 1, 69713099375690355144350868000⟩, ⟨4, 2, 2, -33250427484681252394012464000⟩, ⟨4, 3, 0, -61070946769949537252467944000⟩, ⟨4, 3, 1, 241715678929623559748512656000⟩, ⟨4, 3, 2, -29208095133935761384409376000⟩, ⟨4, 4, 0, -101974251643201836781161048000⟩, ⟨4, 4, 1, 353227250346901733072794986000⟩, ⟨4, 4, 2, 125901271614705899358533256000⟩, ⟨4, 5, 0, 24725204306992281047199552000⟩, ⟨4, 5, 1, -2536492082789240211319992000⟩, ⟨4, 6, 0, 14865560752464381794154012000⟩]
private def S4_P_base_10 : List Mon4 := [⟨5, 0, 0, -37296676560238587143145648000⟩, ⟨5, 0, 1, -17648550687405996655616088000⟩, ⟨5, 1, 0, -5671129028387177357353890000⟩, ⟨5, 1, 1, -14003468576719551324637704000⟩, ⟨5, 2, 0, 8971700916304593906953976000⟩, ⟨5, 2, 1, 43521713472510930862331280000⟩, ⟨5, 3, 0, 21838947817926695527750140000⟩, ⟨5, 3, 1, 131447232277868232449683344000⟩, ⟨5, 4, 0, 24725204306992281047199552000⟩, ⟨5, 4, 1, -2536492082789240211319992000⟩, ⟨5, 5, 0, -108087500880902591079260922000⟩, ⟨5, 5, 1, -286418484386945467339111560000⟩]
private def S4_P_base_11 : List Mon4 := [⟨5, 6, 0, -81808475247941617969633224000⟩, ⟨6, 0, 0, -10045463633069325944687820000⟩, ⟨6, 1, 0, -5811038243413090288906536000⟩, ⟨6, 2, 0, 25099086079095385908410244000⟩, ⟨6, 3, 0, 55575426340928046523780656000⟩, ⟨6, 4, 0, 14865560752464381794154012000⟩, ⟨6, 5, 0, -81808475247941617969633224000⟩, ⟨6, 6, 0, 51193438361274733775916588000⟩]
def S4_P_base_qs : List (List Mon4) := [S4_P_base_0, S4_P_base_1, S4_P_base_2, S4_P_base_3, S4_P_base_4, S4_P_base_5, S4_P_base_6, S4_P_base_7, S4_P_base_8, S4_P_base_9, S4_P_base_10, S4_P_base_11]
private def S4_R_base_0 : List Mon4 := [⟨0, 0, 0, -4827464996477142880417788000⟩, ⟨0, 0, 1, 9206953093986149009703888000⟩, ⟨0, 0, 2, 10259508619379995331997564000⟩, ⟨0, 0, 3, 2680508903827377736935360000⟩, ⟨0, 0, 4, 617262348234952374902640000⟩, ⟨0, 0, 5, 30189820679014936262400000⟩, ⟨0, 0, 6, 32325438125702115801792000⟩, ⟨0, 1, 0, 1776437568483560262325584000⟩, ⟨0, 1, 1, 295021616343457376733822000⟩, ⟨0, 1, 2, 2577740443299164117199456000⟩, ⟨0, 1, 3, -469546731985241216070072000⟩, ⟨0, 1, 4, -3729088862371171079827200000⟩]
private def S4_R_base_1 : List Mon4 := [⟨0, 1, 5, -402162209963721929871072000⟩, ⟨0, 2, 0, 8278879695972539443229286000⟩, ⟨0, 2, 1, 2837088827967774249688896000⟩, ⟨0, 2, 2, -639875786697410851598472000⟩, ⟨0, 2, 3, 7950769635332093951037888000⟩, ⟨0, 2, 4, -5336535627534164335948512000⟩, ⟨0, 3, 0, 5020727658610212103672656000⟩, ⟨0, 3, 1, -1474733484005264564802336000⟩, ⟨0, 3, 2, -9973506069623211621770880000⟩, ⟨0, 3, 3, 3632321393189044327366056000⟩, ⟨0, 4, 0, 630809027278386383340144000⟩, ⟨0, 4, 1, -17178005056446069013542672000⟩]
private def S4_R_base_2 : List Mon4 := [⟨0, 4, 2, -11634987768886578839453172000⟩, ⟨0, 5, 0, -6582376917966024500526432000⟩, ⟨0, 5, 1, -15817572300954700309437558000⟩, ⟨0, 6, 0, -5474010645808119577452906000⟩, ⟨1, 0, 0, 1776437568483560262325584000⟩, ⟨1, 0, 1, 295021616343457376733822000⟩, ⟨1, 0, 2, 2577740443299164117199456000⟩, ⟨1, 0, 3, -469546731985241216070072000⟩, ⟨1, 0, 4, -3729088862371171079827200000⟩, ⟨1, 0, 5, -402162209963721929871072000⟩, ⟨1, 1, 0, -1522219460550747643038816000⟩, ⟨1, 1, 1, 3230283379527940977141516000⟩]
private def S4_R_base_3 : List Mon4 := [⟨1, 1, 2, -27523990135181854427563296000⟩, ⟨1, 1, 3, -16541995883776442116362864000⟩, ⟨1, 1, 4, 21001660521518949027630336000⟩, ⟨1, 1, 5, 11352331298878987733027712000⟩, ⟨1, 2, 0, 62077266180194576682294000⟩, ⟨1, 2, 1, 14309703567602160850423368000⟩, ⟨1, 2, 2, -32513908497602603027872608000⟩, ⟨1, 2, 3, 12592802567677712221178568000⟩, ⟨1, 2, 4, 32544752119533781061657184000⟩, ⟨1, 3, 0, 4454418793277790779782032000⟩, ⟨1, 3, 1, -22718485152033426489267072000⟩, ⟨1, 3, 2, -17434933548194923825990464000⟩]
private def S4_R_base_4 : List Mon4 := [⟨1, 3, 3, 35161432822131307668401040000⟩, ⟨1, 4, 0, 5043398446327177719486396000⟩, ⟨1, 4, 1, -27823755345923289333899934000⟩, ⟨1, 4, 2, 5646157372313955693487368000⟩, ⟨1, 5, 0, 9153362977555979811991824000⟩, ⟨1, 5, 1, 7297953945491956781979252000⟩, ⟨1, 6, 0, 6031800136802491969954806000⟩, ⟨2, 0, 0, 8278879695972539443229286000⟩, ⟨2, 0, 1, 2837088827967774249688896000⟩, ⟨2, 0, 2, -639875786697410851598472000⟩, ⟨2, 0, 3, 7950769635332093951037888000⟩, ⟨2, 0, 4, -5336535627534164335948512000⟩]
private def S4_R_base_5 : List Mon4 := [⟨2, 1, 0, 62077266180194576682294000⟩, ⟨2, 1, 1, 14309703567602160850423368000⟩, ⟨2, 1, 2, -32513908497602603027872608000⟩, ⟨2, 1, 3, 12592802567677712221178568000⟩, ⟨2, 1, 4, 32544752119533781061657184000⟩, ⟨2, 2, 0, 7595985745753221516872634000⟩, ⟨2, 2, 1, -20846000806462994198430240000⟩, ⟨2, 2, 2, -641278579631535311192496000⟩, ⟨2, 2, 3, 73936564911354764762079552000⟩, ⟨2, 2, 4, -13194129407409479500636896000⟩, ⟨2, 3, 0, -30830073692222834428232988000⟩, ⟨2, 3, 1, -3032968365818191921281084000⟩]
private def S4_R_base_6 : List Mon4 := [⟨2, 3, 2, 29327613559829581043018664000⟩, ⟨2, 3, 3, 1598807687648600800984536000⟩, ⟨2, 4, 0, -27337836967190591940538902000⟩, ⟨2, 4, 1, 97170529712117386227218208000⟩, ⟨2, 4, 2, -21758650078389317160999624000⟩, ⟨2, 5, 0, 12610892584080949518829854000⟩, ⟨2, 5, 1, 44511964023208656862910484000⟩, ⟨2, 6, 0, 23615935951725442513502622000⟩, ⟨3, 0, 0, 5020727658610212103672656000⟩, ⟨3, 0, 1, -1474733484005264564802336000⟩, ⟨3, 0, 2, -9973506069623211621770880000⟩, ⟨3, 0, 3, 3632321393189044327366056000⟩]
private def S4_R_base_7 : List Mon4 := [⟨3, 1, 0, 4454418793277790779782032000⟩, ⟨3, 1, 1, -22718485152033426489267072000⟩, ⟨3, 1, 2, -17434933548194923825990464000⟩, ⟨3, 1, 3, 35161432822131307668401040000⟩, ⟨3, 2, 0, -30830073692222834428232988000⟩, ⟨3, 2, 1, -3032968365818191921281084000⟩, ⟨3, 2, 2, 29327613559829581043018664000⟩, ⟨3, 2, 3, 1598807687648600800984536000⟩, ⟨3, 3, 0, -34141972527990625461576336000⟩, ⟨3, 3, 1, 75175199256778222190935500000⟩, ⟨3, 3, 2, -210497258592135171612559296000⟩, ⟨3, 3, 3, 28626441646512844095857280000⟩]
private def S4_R_base_8 : List Mon4 := [⟨3, 4, 0, -27552560518254002179670568000⟩, ⟨3, 4, 1, 111371502836722937697623196000⟩, ⟨3, 4, 2, -80347732474733295714599688000⟩, ⟨3, 5, 0, -17515821496644076292295840000⟩, ⟨3, 5, 1, 51072623113700664618072084000⟩, ⟨3, 6, 0, 14652788432817007495701756000⟩, ⟨4, 0, 0, 630809027278386383340144000⟩, ⟨4, 0, 1, -17178005056446069013542672000⟩, ⟨4, 0, 2, -11634987768886578839453172000⟩, ⟨4, 1, 0, 5043398446327177719486396000⟩, ⟨4, 1, 1, -27823755345923289333899934000⟩, ⟨4, 1, 2, 5646157372313955693487368000⟩]
private def S4_R_base_9 : List Mon4 := [⟨4, 2, 0, -27337836967190591940538902000⟩, ⟨4, 2, 1, 97170529712117386227218208000⟩, ⟨4, 2, 2, -21758650078389317160999624000⟩, ⟨4, 3, 0, -27552560518254002179670568000⟩, ⟨4, 3, 1, 111371502836722937697623196000⟩, ⟨4, 3, 2, -80347732474733295714599688000⟩, ⟨4, 4, 0, -55752377667471875483832816000⟩, ⟨4, 4, 1, 198885118476172445741782512000⟩, ⟨4, 4, 2, -17121361956288545955453300000⟩, ⟨4, 5, 0, -36921563343786813397228908000⟩, ⟨4, 5, 1, 21351108950640549865302210000⟩, ⟨4, 6, 0, -8759270612385172579404474000⟩]
private def S4_R_base_10 : List Mon4 := [⟨5, 0, 0, -6582376917966024500526432000⟩, ⟨5, 0, 1, -15817572300954700309437558000⟩, ⟨5, 1, 0, 9153362977555979811991824000⟩, ⟨5, 1, 1, 7297953945491956781979252000⟩, ⟨5, 2, 0, 12610892584080949518829854000⟩, ⟨5, 2, 1, 44511964023208656862910484000⟩, ⟨5, 3, 0, -17515821496644076292295840000⟩, ⟨5, 3, 1, 51072623113700664618072084000⟩, ⟨5, 4, 0, -36921563343786813397228908000⟩, ⟨5, 4, 1, 21351108950640549865302210000⟩, ⟨5, 5, 0, -97636651004462076222308208000⟩, ⟨5, 5, 1, -79602577755053841754441560000⟩]
private def S4_R_base_11 : List Mon4 := [⟨5, 6, 0, -46429131069068871920655474000⟩, ⟨6, 0, 0, -5474010645808119577452906000⟩, ⟨6, 1, 0, 6031800136802491969954806000⟩, ⟨6, 2, 0, 23615935951725442513502622000⟩, ⟨6, 3, 0, 14652788432817007495701756000⟩, ⟨6, 4, 0, -8759270612385172579404474000⟩, ⟨6, 5, 0, -46429131069068871920655474000⟩, ⟨6, 6, 0, 9622799082737971311733398000⟩]
def S4_R_base_qs : List (List Mon4) := [S4_R_base_0, S4_R_base_1, S4_R_base_2, S4_R_base_3, S4_R_base_4, S4_R_base_5, S4_R_base_6, S4_R_base_7, S4_R_base_8, S4_R_base_9, S4_R_base_10, S4_R_base_11]

noncomputable def S4_P_fn (a b c : ℝ) : ℝ := S4_FP0_val a b * projectedPower a b c 0 + S4_FP1_val a b * projectedPower a b c 1 + S4_FP2_val a b * projectedPower a b c 2 + S4_FP3_val a b * projectedPower a b c 3 + S4_FP4_val a b * projectedPower a b c 4 + S4_FP5_val a b * projectedPower a b c 5 + S4_FP6_val a b * projectedPower a b c 6

lemma S4_P_sym (a b c : ℝ) : S4_P_fn a b c = S4_P_fn b a c := by
  dsimp [S4_P_fn]
  rw [S4_FP0_sym a b, projectedPower_swapUV_0 a b c, S4_FP1_sym a b, projectedPower_swapUV_1 a b c, S4_FP2_sym a b, projectedPower_swapUV_2 a b c, S4_FP3_sym a b, projectedPower_swapUV_3 a b c, S4_FP4_sym a b, projectedPower_swapUV_4 a b c, S4_FP5_sym a b, projectedPower_swapUV_5 a b c, S4_FP6_sym a b, projectedPower_swapUV_6 a b c]

lemma S4_P_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S4_P_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S4_P_fn, S4_FP0_val, S4_FP1_val, S4_FP2_val, S4_FP3_val, S4_FP4_val, S4_FP5_val, S4_FP6_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S4_FP0_psd (n := 7) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S4_FP1_psd (n := 6) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S4_FP2_psd (n := 5) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S4_FP3_psd (n := 4) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S4_FP4_psd (n := 3) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S4_FP5_psd (n := 2) (k := 5)
  have h6 := fBlock_center_term_nonneg hM601 hUnit c S4_FP6_psd (n := 1) (k := 6)
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private def S4_P_raw_qs : List (List Mon4) := mulTermsByM S4_FP0_MList (scaleM S4_FP0_sc q0_r) ++ mulTermsByM S4_FP1_MList (scaleM S4_FP1_sc q1_r) ++ mulTermsByM S4_FP2_MList (scaleM S4_FP2_sc q2_r) ++ mulTermsByM S4_FP3_MList (scaleM S4_FP3_sc q3_r) ++ mulTermsByM S4_FP4_MList (scaleM S4_FP4_sc q4_r) ++ mulTermsByM S4_FP5_MList (scaleM S4_FP5_sc q5_r) ++ mulTermsByM S4_FP6_MList (scaleM S4_FP6_sc q6_r)

private theorem S4_P_raw_bounds :
    (S4_P_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S4_P_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S4_P_raw_qs.length ≤ 1024 ∧ S4_P_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S4_P_raw_qs) (toSTreeM S4_P_base_qs) = true := by decide +kernel

lemma S4_P_base_eq (u v t : ℝ) :
    evalMM u v t S4_P_base_qs = (S4_Cbase : ℝ) * S4_P_fn u v t := by
  have hb := S4_P_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S4_FP0_MList (scaleM S4_FP0_sc q0_r)) =
      (S4_Cbase : ℝ) * (S4_FP0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S4_FP0_evalM u v t
    calc ((S4_FP0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S4_FP0_MList
        = projectedPower u v t 0 * ((S4_FP0_sc : ℝ) * evalM u v t S4_FP0_MList) := by ring
      _ = projectedPower u v t 0 * ((S4_Cbase : ℝ) * S4_FP0_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FP0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S4_FP1_MList (scaleM S4_FP1_sc q1_r)) =
      (S4_Cbase : ℝ) * (S4_FP1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S4_FP1_evalM u v t
    calc ((S4_FP1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S4_FP1_MList
        = projectedPower u v t 1 * ((S4_FP1_sc : ℝ) * evalM u v t S4_FP1_MList) := by ring
      _ = projectedPower u v t 1 * ((S4_Cbase : ℝ) * S4_FP1_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FP1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S4_FP2_MList (scaleM S4_FP2_sc q2_r)) =
      (S4_Cbase : ℝ) * (S4_FP2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S4_FP2_evalM u v t
    calc ((S4_FP2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S4_FP2_MList
        = projectedPower u v t 2 * ((S4_FP2_sc : ℝ) * evalM u v t S4_FP2_MList) := by ring
      _ = projectedPower u v t 2 * ((S4_Cbase : ℝ) * S4_FP2_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FP2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S4_FP3_MList (scaleM S4_FP3_sc q3_r)) =
      (S4_Cbase : ℝ) * (S4_FP3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S4_FP3_evalM u v t
    calc ((S4_FP3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S4_FP3_MList
        = projectedPower u v t 3 * ((S4_FP3_sc : ℝ) * evalM u v t S4_FP3_MList) := by ring
      _ = projectedPower u v t 3 * ((S4_Cbase : ℝ) * S4_FP3_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FP3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S4_FP4_MList (scaleM S4_FP4_sc q4_r)) =
      (S4_Cbase : ℝ) * (S4_FP4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S4_FP4_evalM u v t
    calc ((S4_FP4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S4_FP4_MList
        = projectedPower u v t 4 * ((S4_FP4_sc : ℝ) * evalM u v t S4_FP4_MList) := by ring
      _ = projectedPower u v t 4 * ((S4_Cbase : ℝ) * S4_FP4_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FP4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S4_FP5_MList (scaleM S4_FP5_sc q5_r)) =
      (S4_Cbase : ℝ) * (S4_FP5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S4_FP5_evalM u v t
    calc ((S4_FP5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S4_FP5_MList
        = projectedPower u v t 5 * ((S4_FP5_sc : ℝ) * evalM u v t S4_FP5_MList) := by ring
      _ = projectedPower u v t 5 * ((S4_Cbase : ℝ) * S4_FP5_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FP5_val u v * projectedPower u v t 5) := by ring
  have h6 : evalMM u v t (mulTermsByM S4_FP6_MList (scaleM S4_FP6_sc q6_r)) =
      (S4_Cbase : ℝ) * (S4_FP6_val u v * projectedPower u v t 6) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q6_r]
    have hm := S4_FP6_evalM u v t
    calc ((S4_FP6_sc : ℝ) * projectedPower u v t 6) * evalM u v t S4_FP6_MList
        = projectedPower u v t 6 * ((S4_FP6_sc : ℝ) * evalM u v t S4_FP6_MList) := by ring
      _ = projectedPower u v t 6 * ((S4_Cbase : ℝ) * S4_FP6_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FP6_val u v * projectedPower u v t 6) := by ring
  dsimp [S4_P_raw_qs, S4_P_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5, h6]


noncomputable def S4_R_fn (a b c : ℝ) : ℝ := S4_FR0_val a b * projectedPower a b c 0 + S4_FR1_val a b * projectedPower a b c 1 + S4_FR2_val a b * projectedPower a b c 2 + S4_FR3_val a b * projectedPower a b c 3 + S4_FR4_val a b * projectedPower a b c 4 + S4_FR5_val a b * projectedPower a b c 5 + S4_FR6_val a b * projectedPower a b c 6

lemma S4_R_sym (a b c : ℝ) : S4_R_fn a b c = S4_R_fn b a c := by
  dsimp [S4_R_fn]
  rw [S4_FR0_sym a b, projectedPower_swapUV_0 a b c, S4_FR1_sym a b, projectedPower_swapUV_1 a b c, S4_FR2_sym a b, projectedPower_swapUV_2 a b c, S4_FR3_sym a b, projectedPower_swapUV_3 a b c, S4_FR4_sym a b, projectedPower_swapUV_4 a b c, S4_FR5_sym a b, projectedPower_swapUV_5 a b c, S4_FR6_sym a b, projectedPower_swapUV_6 a b c]

lemma S4_R_center_nonneg (hM601 : M601) {Y : Points 7} (hUnit : UnitPoints Y) (c : Fin 7) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, S4_R_fn ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ := by
  dsimp [S4_R_fn, S4_FR0_val, S4_FR1_val, S4_FR2_val, S4_FR3_val, S4_FR4_val, S4_FR5_val, S4_FR6_val]
  simp only [Finset.sum_add_distrib]
  have h0 := fBlock_center_term_nonneg hM601 hUnit c S4_FR0_psd (n := 7) (k := 0)
  have h1 := fBlock_center_term_nonneg hM601 hUnit c S4_FR1_psd (n := 6) (k := 1)
  have h2 := fBlock_center_term_nonneg hM601 hUnit c S4_FR2_psd (n := 5) (k := 2)
  have h3 := fBlock_center_term_nonneg hM601 hUnit c S4_FR3_psd (n := 4) (k := 3)
  have h4 := fBlock_center_term_nonneg hM601 hUnit c S4_FR4_psd (n := 3) (k := 4)
  have h5 := fBlock_center_term_nonneg hM601 hUnit c S4_FR5_psd (n := 2) (k := 5)
  have h6 := fBlock_center_term_nonneg hM601 hUnit c S4_FR6_psd (n := 1) (k := 6)
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private def S4_R_raw_qs : List (List Mon4) := mulTermsByM S4_FR0_MList (scaleM S4_FR0_sc q0_r) ++ mulTermsByM S4_FR1_MList (scaleM S4_FR1_sc q1_r) ++ mulTermsByM S4_FR2_MList (scaleM S4_FR2_sc q2_r) ++ mulTermsByM S4_FR3_MList (scaleM S4_FR3_sc q3_r) ++ mulTermsByM S4_FR4_MList (scaleM S4_FR4_sc q4_r) ++ mulTermsByM S4_FR5_MList (scaleM S4_FR5_sc q5_r) ++ mulTermsByM S4_FR6_MList (scaleM S4_FR6_sc q6_r)

private theorem S4_R_raw_bounds :
    (S4_R_raw_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S4_R_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S4_R_raw_qs.length ≤ 1024 ∧ S4_R_base_qs.length ≤ 1024 ∧
    eqS (toSTreeM S4_R_raw_qs) (toSTreeM S4_R_base_qs) = true := by decide +kernel

lemma S4_R_base_eq (u v t : ℝ) :
    evalMM u v t S4_R_base_qs = (S4_Cbase : ℝ) * S4_R_fn u v t := by
  have hb := S4_R_raw_bounds
  have heq := evalMM_of_eqS hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 u v t
  rw [← heq]
  have h0 : evalMM u v t (mulTermsByM S4_FR0_MList (scaleM S4_FR0_sc q0_r)) =
      (S4_Cbase : ℝ) * (S4_FR0_val u v * projectedPower u v t 0) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q0_r]
    have hm := S4_FR0_evalM u v t
    calc ((S4_FR0_sc : ℝ) * projectedPower u v t 0) * evalM u v t S4_FR0_MList
        = projectedPower u v t 0 * ((S4_FR0_sc : ℝ) * evalM u v t S4_FR0_MList) := by ring
      _ = projectedPower u v t 0 * ((S4_Cbase : ℝ) * S4_FR0_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FR0_val u v * projectedPower u v t 0) := by ring
  have h1 : evalMM u v t (mulTermsByM S4_FR1_MList (scaleM S4_FR1_sc q1_r)) =
      (S4_Cbase : ℝ) * (S4_FR1_val u v * projectedPower u v t 1) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q1_r]
    have hm := S4_FR1_evalM u v t
    calc ((S4_FR1_sc : ℝ) * projectedPower u v t 1) * evalM u v t S4_FR1_MList
        = projectedPower u v t 1 * ((S4_FR1_sc : ℝ) * evalM u v t S4_FR1_MList) := by ring
      _ = projectedPower u v t 1 * ((S4_Cbase : ℝ) * S4_FR1_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FR1_val u v * projectedPower u v t 1) := by ring
  have h2 : evalMM u v t (mulTermsByM S4_FR2_MList (scaleM S4_FR2_sc q2_r)) =
      (S4_Cbase : ℝ) * (S4_FR2_val u v * projectedPower u v t 2) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q2_r]
    have hm := S4_FR2_evalM u v t
    calc ((S4_FR2_sc : ℝ) * projectedPower u v t 2) * evalM u v t S4_FR2_MList
        = projectedPower u v t 2 * ((S4_FR2_sc : ℝ) * evalM u v t S4_FR2_MList) := by ring
      _ = projectedPower u v t 2 * ((S4_Cbase : ℝ) * S4_FR2_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FR2_val u v * projectedPower u v t 2) := by ring
  have h3 : evalMM u v t (mulTermsByM S4_FR3_MList (scaleM S4_FR3_sc q3_r)) =
      (S4_Cbase : ℝ) * (S4_FR3_val u v * projectedPower u v t 3) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q3_r]
    have hm := S4_FR3_evalM u v t
    calc ((S4_FR3_sc : ℝ) * projectedPower u v t 3) * evalM u v t S4_FR3_MList
        = projectedPower u v t 3 * ((S4_FR3_sc : ℝ) * evalM u v t S4_FR3_MList) := by ring
      _ = projectedPower u v t 3 * ((S4_Cbase : ℝ) * S4_FR3_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FR3_val u v * projectedPower u v t 3) := by ring
  have h4 : evalMM u v t (mulTermsByM S4_FR4_MList (scaleM S4_FR4_sc q4_r)) =
      (S4_Cbase : ℝ) * (S4_FR4_val u v * projectedPower u v t 4) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q4_r]
    have hm := S4_FR4_evalM u v t
    calc ((S4_FR4_sc : ℝ) * projectedPower u v t 4) * evalM u v t S4_FR4_MList
        = projectedPower u v t 4 * ((S4_FR4_sc : ℝ) * evalM u v t S4_FR4_MList) := by ring
      _ = projectedPower u v t 4 * ((S4_Cbase : ℝ) * S4_FR4_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FR4_val u v * projectedPower u v t 4) := by ring
  have h5 : evalMM u v t (mulTermsByM S4_FR5_MList (scaleM S4_FR5_sc q5_r)) =
      (S4_Cbase : ℝ) * (S4_FR5_val u v * projectedPower u v t 5) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q5_r]
    have hm := S4_FR5_evalM u v t
    calc ((S4_FR5_sc : ℝ) * projectedPower u v t 5) * evalM u v t S4_FR5_MList
        = projectedPower u v t 5 * ((S4_FR5_sc : ℝ) * evalM u v t S4_FR5_MList) := by ring
      _ = projectedPower u v t 5 * ((S4_Cbase : ℝ) * S4_FR5_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FR5_val u v * projectedPower u v t 5) := by ring
  have h6 : evalMM u v t (mulTermsByM S4_FR6_MList (scaleM S4_FR6_sc q6_r)) =
      (S4_Cbase : ℝ) * (S4_FR6_val u v * projectedPower u v t 6) := by
    rw [evalMM_mulTermsByM, evalM_scaleM, evalM_q6_r]
    have hm := S4_FR6_evalM u v t
    calc ((S4_FR6_sc : ℝ) * projectedPower u v t 6) * evalM u v t S4_FR6_MList
        = projectedPower u v t 6 * ((S4_FR6_sc : ℝ) * evalM u v t S4_FR6_MList) := by ring
      _ = projectedPower u v t 6 * ((S4_Cbase : ℝ) * S4_FR6_val u v) := by rw [hm]
      _ = (S4_Cbase : ℝ) * (S4_FR6_val u v * projectedPower u v t 6) := by ring
  dsimp [S4_R_raw_qs, S4_R_fn]
  simp only [evalMM_append]
  linarith only [h0, h1, h2, h3, h4, h5, h6]

end Sphere.Work.M604
