import SphereWork.M604.Slab0_F

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S0_HA_cs : List ℤ := [491574496266138176, 157404863487081216, -539996326747322496, 424526746487341824, 196315514986655008, -464654977015086848, 504570953625202880, 469139169246593408, -99484885395722400, -42757349427048816, 8880856125735081]
def S0_HA_den : ℤ := 72057594037927936
noncomputable def S0_HA (t : ℝ) : ℝ := poly1D S0_HA_cs t / (S0_HA_den : ℝ)
lemma S0_HA_den_pos : (0 : ℤ) < S0_HA_den := by unfold S0_HA_den; decide

lemma S0_HA_evalM (u v t : ℝ) :
    (S0_HA_den : ℝ) * S0_HA u = evalM u v t (poly1DToM S0_HA_cs) := by
  have hd : (0 : ℝ) < (S0_HA_den : ℝ) := by exact_mod_cast S0_HA_den_pos
  unfold S0_HA
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S0_HB_cs : List ℤ := [4503588003232761, 4503720710023640, 4502385333955933, 4496066316525126, 4562842097558524, 4725354337912522, 3730439341451168, 1603270506537556, 5698903711106732, 13609698776954688, 8220815774319569]
def S0_HB_den : ℤ := 9007199254740992
noncomputable def S0_HB (t : ℝ) : ℝ := poly1D S0_HB_cs t / (S0_HB_den : ℝ)
lemma S0_HB_den_pos : (0 : ℤ) < S0_HB_den := by unfold S0_HB_den; decide

lemma S0_HB_evalM (u v t : ℝ) :
    (S0_HB_den : ℝ) * S0_HB u = evalM u v t (poly1DToM S0_HB_cs) := by
  have hd : (0 : ℝ) < (S0_HB_den : ℝ) := by exact_mod_cast S0_HB_den_pos
  unfold S0_HB
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S0_HC_cs : List ℤ := [4503515817110503, 4501886936503500, 4497796381647751, 4568007353287872, 4644733315270292, 3969309763478346, 3141745320233916, 5370950830640500, 8958301769453000, 7297703644952907, 2213779124850155]
def S0_HC_den : ℤ := 9007199254740992
noncomputable def S0_HC (t : ℝ) : ℝ := poly1D S0_HC_cs t / (S0_HC_den : ℝ)
lemma S0_HC_den_pos : (0 : ℤ) < S0_HC_den := by unfold S0_HC_den; decide

lemma S0_HC_evalM (u v t : ℝ) :
    (S0_HC_den : ℝ) * S0_HC u = evalM u v t (poly1DToM S0_HC_cs) := by
  have hd : (0 : ℝ) < (S0_HC_den : ℝ) := by exact_mod_cast S0_HC_den_pos
  unfold S0_HC
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S0_Ba_cs : List ℤ := [-6287162076763964, 2133913846721150, 1343050686828282, -13341457972781428, 6047146494533295, -35285579761232352, -47000051468870528, 32021814151237896, 45600279681726424, 35705241090338420, 18324842265226772]
def S0_Ba_den : ℤ := 72057594037927936
noncomputable def S0_Ba (t : ℝ) : ℝ := poly1D S0_Ba_cs t / (S0_Ba_den : ℝ)
lemma S0_Ba_den_pos : (0 : ℤ) < S0_Ba_den := by unfold S0_Ba_den; decide

lemma S0_Ba_evalM (u v t : ℝ) :
    (S0_Ba_den : ℝ) * S0_Ba u = evalM u v t (poly1DToM S0_Ba_cs) := by
  have hd : (0 : ℝ) < (S0_Ba_den : ℝ) := by exact_mod_cast S0_Ba_den_pos
  unfold S0_Ba
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S0_Cb_cs : List ℤ := [-20529645590470856, 5163342118811493, 18937128948357880, 3277860778610256, -7187072821723400, 3635922590359340, 14276511882163586, 11502604103428948, 9599179414405870, 8491223861735794, 3204581115085703]
def S0_Cb_den : ℤ := 72057594037927936
noncomputable def S0_Cb (t : ℝ) : ℝ := poly1D S0_Cb_cs t / (S0_Cb_den : ℝ)
lemma S0_Cb_den_pos : (0 : ℤ) < S0_Cb_den := by unfold S0_Cb_den; decide

lemma S0_Cb_evalM (u v t : ℝ) :
    (S0_Cb_den : ℝ) * S0_Cb u = evalM u v t (poly1DToM S0_Cb_cs) := by
  have hd : (0 : ℝ) < (S0_Cb_den : ℝ) := by exact_mod_cast S0_Cb_den_pos
  unfold S0_Cb
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

private def S0_HA_ivs : List (ℤ × ℤ) := [(-99, -98)]

private theorem S0_HA_ok :
    (allIntervalsOK (minDiff S0_HA_den S0_HA_cs) 100 S0_HA_ivs &&
      chainOK (-99) (-98) S0_HA_ivs) = true := by decide +kernel


lemma S0_HA_le (t : ℝ) (ht_lo : (-(99 : ℝ) / 100) ≤ t) (ht_hi : t ≤ (-(98 : ℝ) / 100)) :
    S0_HA t ≤ rieszTwo t := by
  have hok := S0_HA_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 100 := by decide
  have hlo : ((-99 : ℤ) : ℝ) ≤ (100 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (100 : ℝ) * t ≤ ((-98 : ℤ) : ℝ) := by push_cast; linarith only [ht_hi]
  have ht1 : t < 1 := by linarith only [ht_hi]
  exact H_le_rieszTwo_of_chain S0_HA_den 100 (-99) (-98) S0_HA_cs S0_HA_ivs
    S0_HA_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S0_HB_ivs : List (ℤ × ℤ) := [(-1584, -788), (-788, -589), (-589, -390), (-390, 8), (8, 406), (406, 804), (804, 1003), (1003, 1202), (1202, 1600)]

private theorem S0_HB_ok :
    (allIntervalsOK (minDiff S0_HB_den S0_HB_cs) 1600 S0_HB_ivs &&
      chainOK (-1584) (1600) S0_HB_ivs) = true := by decide +kernel


lemma S0_HB_le (t : ℝ) (ht_lo : (-(99 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S0_HB t ≤ rieszTwo t := by
  have hok := S0_HB_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 1600 := by decide
  have hlo : ((-1584 : ℤ) : ℝ) ≤ (1600 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (1600 : ℝ) * t ≤ ((1600 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S0_HB_den 1600 (-1584) (1600) S0_HB_cs S0_HB_ivs
    S0_HB_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S0_HC_ivs : List (ℤ × ℤ) := [(-3168, -2770), (-2770, -2372), (-2372, -1974), (-1974, -1576), (-1576, -780), (-780, -382), (-382, 16), (16, 812), (812, 1011), (1011, 1210), (1210, 1608), (1608, 1807), (1807, 2006), (2006, 2404), (2404, 3200)]

private theorem S0_HC_ok :
    (allIntervalsOK (minDiff S0_HC_den S0_HC_cs) 3200 S0_HC_ivs &&
      chainOK (-3168) (3200) S0_HC_ivs) = true := by decide +kernel


lemma S0_HC_le (t : ℝ) (ht_lo : (-(99 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S0_HC t ≤ rieszTwo t := by
  have hok := S0_HC_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 3200 := by decide
  have hlo : ((-3168 : ℤ) : ℝ) ≤ (3200 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (3200 : ℝ) * t ≤ ((3200 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S0_HC_den 3200 (-3168) (3200) S0_HC_cs S0_HC_ivs
    S0_HC_den_pos hdenI hok.1 hok.2 hlo hhi ht1

end Sphere.Work.M604
