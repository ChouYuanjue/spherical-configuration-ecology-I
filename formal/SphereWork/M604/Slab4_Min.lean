import SphereWork.M604.Slab4_F

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S4_HA_cs : List ℤ := [8822123099559296, 8772697424344256, -3582051130290479, 9595380798847996, 7996690112113413, -19855019550199880, -3374618979078641, 11977689919500320, 13409913113338616, 10720806973481516, -13693255536273312, -7087322265494064, 5799090360998378]
def S4_HA_den : ℤ := 4503599627370496
noncomputable def S4_HA (t : ℝ) : ℝ := poly1D S4_HA_cs t / (S4_HA_den : ℝ)
lemma S4_HA_den_pos : (0 : ℤ) < S4_HA_den := by unfold S4_HA_den; decide

lemma S4_HA_evalM (u v t : ℝ) :
    (S4_HA_den : ℝ) * S4_HA u = evalM u v t (poly1DToM S4_HA_cs) := by
  have hd : (0 : ℝ) < (S4_HA_den : ℝ) := by exact_mod_cast S4_HA_den_pos
  unfold S4_HA
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S4_HB_cs : List ℤ := [4503577593645800, 4503461641607306, 4505626319400438, 4517593633190670, 4378550115941640, 4254920602555324, 6340904602852376, 7575401789389097, -4926341526258572, -15427475080183336, 11045005656146966, 36958686319657864, 18903598731722644]
def S4_HB_den : ℤ := 9007199254740992
noncomputable def S4_HB (t : ℝ) : ℝ := poly1D S4_HB_cs t / (S4_HB_den : ℝ)
lemma S4_HB_den_pos : (0 : ℤ) < S4_HB_den := by unfold S4_HB_den; decide

lemma S4_HB_evalM (u v t : ℝ) :
    (S4_HB_den : ℝ) * S4_HB u = evalM u v t (poly1DToM S4_HB_cs) := by
  have hd : (0 : ℝ) < (S4_HB_den : ℝ) := by exact_mod_cast S4_HB_den_pos
  unfold S4_HB
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S4_HC_cs : List ℤ := [4503559700099032, 4503698169685448, 4506361405308446, 4497499561196836, 4417594979505450, 4600312164672475, 5592312109944694, 4483472032117654, -1393784421296417, -683833025345344, 13320140772506588, 18698683358489888, 7423403847116065]
def S4_HC_den : ℤ := 9007199254740992
noncomputable def S4_HC (t : ℝ) : ℝ := poly1D S4_HC_cs t / (S4_HC_den : ℝ)
lemma S4_HC_den_pos : (0 : ℤ) < S4_HC_den := by unfold S4_HC_den; decide

lemma S4_HC_evalM (u v t : ℝ) :
    (S4_HC_den : ℝ) * S4_HC u = evalM u v t (poly1DToM S4_HC_cs) := by
  have hd : (0 : ℝ) < (S4_HC_den : ℝ) := by exact_mod_cast S4_HC_den_pos
  unfold S4_HC
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S4_Ba_cs : List ℤ := [-1735013119249571, 5095843903057488, 8352065082059584, 517064167543438, -10298104160872628, 299930511130190, 6890209993040696, -17275750077061410, -22233641344394528, -43438287647497976, -17429232348823384, 58215242092447720, 36631011694750200]
def S4_Ba_den : ℤ := 36028797018963968
noncomputable def S4_Ba (t : ℝ) : ℝ := poly1D S4_Ba_cs t / (S4_Ba_den : ℝ)
lemma S4_Ba_den_pos : (0 : ℤ) < S4_Ba_den := by unfold S4_Ba_den; decide

lemma S4_Ba_evalM (u v t : ℝ) :
    (S4_Ba_den : ℝ) * S4_Ba u = evalM u v t (poly1DToM S4_Ba_cs) := by
  have hd : (0 : ℝ) < (S4_Ba_den : ℝ) := by exact_mod_cast S4_Ba_den_pos
  unfold S4_Ba
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S4_Cb_cs : List ℤ := [-12428847733362716, 3714030238273304, 7010662092697046, 2630742463886140, -636773587582215, 1182270860324864, 4092339769225155, -3558663014389736, -11140022739800978, 6728558420287832, 30395338880282468, 23010299835994416, 4627761373424281]
def S4_Cb_den : ℤ := 36028797018963968
noncomputable def S4_Cb (t : ℝ) : ℝ := poly1D S4_Cb_cs t / (S4_Cb_den : ℝ)
lemma S4_Cb_den_pos : (0 : ℤ) < S4_Cb_den := by unfold S4_Cb_den; decide

lemma S4_Cb_evalM (u v t : ℝ) :
    (S4_Cb_den : ℝ) * S4_Cb u = evalM u v t (poly1DToM S4_Cb_cs) := by
  have hd : (0 : ℝ) < (S4_Cb_den : ℝ) := by exact_mod_cast S4_Cb_den_pos
  unfold S4_Cb
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

private def S4_HA_ivs : List (ℤ × ℤ) := [(-93, -90)]

private theorem S4_HA_ok :
    (allIntervalsOK (minDiff S4_HA_den S4_HA_cs) 100 S4_HA_ivs &&
      chainOK (-93) (-90) S4_HA_ivs) = true := by decide +kernel


lemma S4_HA_le (t : ℝ) (ht_lo : (-(93 : ℝ) / 100) ≤ t) (ht_hi : t ≤ (-(90 : ℝ) / 100)) :
    S4_HA t ≤ rieszTwo t := by
  have hok := S4_HA_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 100 := by decide
  have hlo : ((-93 : ℤ) : ℝ) ≤ (100 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (100 : ℝ) * t ≤ ((-90 : ℤ) : ℝ) := by push_cast; linarith only [ht_hi]
  have ht1 : t < 1 := by linarith only [ht_hi]
  exact H_le_rieszTwo_of_chain S4_HA_den 100 (-93) (-90) S4_HA_cs S4_HA_ivs
    S4_HA_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S4_HB_ivs : List (ℤ × ℤ) := [(-5952, -4408), (-4408, -4022), (-4022, -3636), (-3636, -2864), (-2864, -1320), (-1320, 224), (224, 1768), (1768, 3312), (3312, 4856), (4856, 5049), (5049, 5242), (5242, 5628), (5628, 6400)]

private theorem S4_HB_ok :
    (allIntervalsOK (minDiff S4_HB_den S4_HB_cs) 6400 S4_HB_ivs &&
      chainOK (-5952) (6400) S4_HB_ivs) = true := by decide +kernel


lemma S4_HB_le (t : ℝ) (ht_lo : (-(93 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S4_HB t ≤ rieszTwo t := by
  have hok := S4_HB_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 6400 := by decide
  have hlo : ((-5952 : ℤ) : ℝ) ≤ (6400 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (6400 : ℝ) * t ≤ ((6400 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S4_HB_den 6400 (-5952) (6400) S4_HB_cs S4_HB_ivs
    S4_HB_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S4_HC_ivs : List (ℤ × ℤ) := [(-1488, -1295), (-1295, -1102), (-1102, -716), (-716, -330), (-330, 56), (56, 442), (442, 828), (828, 1021), (1021, 1214), (1214, 1600)]

private theorem S4_HC_ok :
    (allIntervalsOK (minDiff S4_HC_den S4_HC_cs) 1600 S4_HC_ivs &&
      chainOK (-1488) (1600) S4_HC_ivs) = true := by decide +kernel


lemma S4_HC_le (t : ℝ) (ht_lo : (-(93 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S4_HC t ≤ rieszTwo t := by
  have hok := S4_HC_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 1600 := by decide
  have hlo : ((-1488 : ℤ) : ℝ) ≤ (1600 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (1600 : ℝ) * t ≤ ((1600 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S4_HC_den 1600 (-1488) (1600) S4_HC_cs S4_HC_ivs
    S4_HC_den_pos hdenI hok.1 hok.2 hlo hhi ht1

end Sphere.Work.M604
