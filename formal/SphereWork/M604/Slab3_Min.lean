import SphereWork.M604.Slab3_F

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S3_HA_cs : List ℤ := [114014674701076704, 129092083405984736, -127255732690530816, -78075373286055232, 120045564461377568, -5544028704764544, 10332746605253912, 97291733566783936, 14411517214840838, -10623358036963664, 5322621391206615]
def S3_HA_den : ℤ := 18014398509481984
noncomputable def S3_HA (t : ℝ) : ℝ := poly1D S3_HA_cs t / (S3_HA_den : ℝ)
lemma S3_HA_den_pos : (0 : ℤ) < S3_HA_den := by unfold S3_HA_den; decide

lemma S3_HA_evalM (u v t : ℝ) :
    (S3_HA_den : ℝ) * S3_HA u = evalM u v t (poly1DToM S3_HA_cs) := by
  have hd : (0 : ℝ) < (S3_HA_den : ℝ) := by exact_mod_cast S3_HA_den_pos
  unfold S3_HA
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S3_HB_cs : List ℤ := [4503565468328616, 4504605307427977, 4494117577774418, 4477993732936712, 4768981941028259, 4969507827174324, 2268689046628512, -158429016760751, 8131886154717110, 16510305865333492, 8465868510578829]
def S3_HB_den : ℤ := 9007199254740992
noncomputable def S3_HB (t : ℝ) : ℝ := poly1D S3_HB_cs t / (S3_HB_den : ℝ)
lemma S3_HB_den_pos : (0 : ℤ) < S3_HB_den := by unfold S3_HB_den; decide

lemma S3_HB_evalM (u v t : ℝ) :
    (S3_HB_den : ℝ) * S3_HB u = evalM u v t (poly1DToM S3_HB_cs) := by
  have hd : (0 : ℝ) < (S3_HB_den : ℝ) := by exact_mod_cast S3_HB_den_pos
  unfold S3_HB
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S3_HC_cs : List ℤ := [9007139071643152, 9006108775777422, 9002749540871040, 9055805492485794, 9158913718651602, 8505483796684772, 7235854914725182, 9787783301555324, 15755397802729498, 14069341932020166, 4776443473675611]
def S3_HC_den : ℤ := 18014398509481984
noncomputable def S3_HC (t : ℝ) : ℝ := poly1D S3_HC_cs t / (S3_HC_den : ℝ)
lemma S3_HC_den_pos : (0 : ℤ) < S3_HC_den := by unfold S3_HC_den; decide

lemma S3_HC_evalM (u v t : ℝ) :
    (S3_HC_den : ℝ) * S3_HC u = evalM u v t (poly1DToM S3_HC_cs) := by
  have hd : (0 : ℝ) < (S3_HC_den : ℝ) := by exact_mod_cast S3_HC_den_pos
  unfold S3_HC
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S3_Ba_cs : List ℤ := [-5517534370587071, 18858658113867636, 26485173265939108, 8727753466770212, -15478110684253048, -38405504791742848, -44140134381934816, -162949773431289536, -35614867700358752, 161527756929983776, 52763069427375016]
def S3_Ba_den : ℤ := 144115188075855872
noncomputable def S3_Ba (t : ℝ) : ℝ := poly1D S3_Ba_cs t / (S3_Ba_den : ℝ)
lemma S3_Ba_den_pos : (0 : ℤ) < S3_Ba_den := by unfold S3_Ba_den; decide

lemma S3_Ba_evalM (u v t : ℝ) :
    (S3_Ba_den : ℝ) * S3_Ba u = evalM u v t (poly1DToM S3_Ba_cs) := by
  have hd : (0 : ℝ) < (S3_Ba_den : ℝ) := by exact_mod_cast S3_Ba_den_pos
  unfold S3_Ba
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S3_Cb_cs : List ℤ := [-21457350699837992, 9197904497738116, 15494424188548374, 3647285589572238, -3856498554804720, -74576241070480, 5019722090084252, 14423593005082734, 26786465753380228, 21203118096345444, 5523188159937849]
def S3_Cb_den : ℤ := 72057594037927936
noncomputable def S3_Cb (t : ℝ) : ℝ := poly1D S3_Cb_cs t / (S3_Cb_den : ℝ)
lemma S3_Cb_den_pos : (0 : ℤ) < S3_Cb_den := by unfold S3_Cb_den; decide

lemma S3_Cb_evalM (u v t : ℝ) :
    (S3_Cb_den : ℝ) * S3_Cb u = evalM u v t (poly1DToM S3_Cb_cs) := by
  have hd : (0 : ℝ) < (S3_Cb_den : ℝ) := by exact_mod_cast S3_Cb_den_pos
  unfold S3_Cb
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

private def S3_HA_ivs : List (ℤ × ℤ) := [(-94, -93)]

private theorem S3_HA_ok :
    (allIntervalsOK (minDiff S3_HA_den S3_HA_cs) 100 S3_HA_ivs &&
      chainOK (-94) (-93) S3_HA_ivs) = true := by decide +kernel


lemma S3_HA_le (t : ℝ) (ht_lo : (-(94 : ℝ) / 100) ≤ t) (ht_hi : t ≤ (-(93 : ℝ) / 100)) :
    S3_HA t ≤ rieszTwo t := by
  have hok := S3_HA_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 100 := by decide
  have hlo : ((-94 : ℤ) : ℝ) ≤ (100 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (100 : ℝ) * t ≤ ((-93 : ℤ) : ℝ) := by push_cast; linarith only [ht_hi]
  have ht1 : t < 1 := by linarith only [ht_hi]
  exact H_le_rieszTwo_of_chain S3_HA_den 100 (-94) (-93) S3_HA_cs S3_HA_ivs
    S3_HA_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S3_HB_ivs : List (ℤ × ℤ) := [(-3008, -2232), (-2232, -2038), (-2038, -1844), (-1844, -1456), (-1456, -1068), (-1068, -680), (-680, 96), (96, 484), (484, 872), (872, 1648), (1648, 2036), (2036, 2133), (2133, 2230), (2230, 2424), (2424, 3200)]

private theorem S3_HB_ok :
    (allIntervalsOK (minDiff S3_HB_den S3_HB_cs) 3200 S3_HB_ivs &&
      chainOK (-3008) (3200) S3_HB_ivs) = true := by decide +kernel


lemma S3_HB_le (t : ℝ) (ht_lo : (-(94 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S3_HB t ≤ rieszTwo t := by
  have hok := S3_HB_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 3200 := by decide
  have hlo : ((-3008 : ℤ) : ℝ) ≤ (3200 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (3200 : ℝ) * t ≤ ((3200 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S3_HB_den 3200 (-3008) (3200) S3_HB_cs S3_HB_ivs
    S3_HB_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S3_HC_ivs : List (ℤ × ℤ) := [(-752, -655), (-655, -558), (-558, -364), (-364, -170), (-170, 24), (24, 218), (218, 315), (315, 412), (412, 800)]

private theorem S3_HC_ok :
    (allIntervalsOK (minDiff S3_HC_den S3_HC_cs) 800 S3_HC_ivs &&
      chainOK (-752) (800) S3_HC_ivs) = true := by decide +kernel


lemma S3_HC_le (t : ℝ) (ht_lo : (-(94 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S3_HC t ≤ rieszTwo t := by
  have hok := S3_HC_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 800 := by decide
  have hlo : ((-752 : ℤ) : ℝ) ≤ (800 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (800 : ℝ) * t ≤ ((800 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S3_HC_den 800 (-752) (800) S3_HC_cs S3_HC_ivs
    S3_HC_den_pos hdenI hok.1 hok.2 hlo hhi ht1

end Sphere.Work.M604
