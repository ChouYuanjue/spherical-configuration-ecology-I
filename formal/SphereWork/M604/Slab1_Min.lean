import SphereWork.M604.Slab1_F

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S1_HA_cs : List ℤ := [53864706877811152, 47952952470078944, -84053070676292928, -27737194778379508, 91863446728535808, 1954489537745476, 2479275567909860, 57939709542869008, 9655055936744116, 4083259718478471, 12667156858898894]
def S1_HA_den : ℤ := 9007199254740992
noncomputable def S1_HA (t : ℝ) : ℝ := poly1D S1_HA_cs t / (S1_HA_den : ℝ)
lemma S1_HA_den_pos : (0 : ℤ) < S1_HA_den := by unfold S1_HA_den; decide

lemma S1_HA_evalM (u v t : ℝ) :
    (S1_HA_den : ℝ) * S1_HA u = evalM u v t (poly1DToM S1_HA_cs) := by
  have hd : (0 : ℝ) < (S1_HA_den : ℝ) := by exact_mod_cast S1_HA_den_pos
  unfold S1_HA
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S1_HB_cs : List ℤ := [4503579125066664, 4504096360685706, 4498805752332326, 4482124832447520, 4679968961632588, 5008815909221268, 2728517245914016, -1020914887430578, 6408352010257659, 18264072054424232, 10728652666575634]
def S1_HB_den : ℤ := 9007199254740992
noncomputable def S1_HB (t : ℝ) : ℝ := poly1D S1_HB_cs t / (S1_HB_den : ℝ)
lemma S1_HB_den_pos : (0 : ℤ) < S1_HB_den := by unfold S1_HB_den; decide

lemma S1_HB_evalM (u v t : ℝ) :
    (S1_HB_den : ℝ) * S1_HB u = evalM u v t (poly1DToM S1_HB_cs) := by
  have hd : (0 : ℝ) < (S1_HB_den : ℝ) := by exact_mod_cast S1_HB_den_pos
  unfold S1_HB
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S1_HC_cs : List ℤ := [9006939666073152, 9002955847362626, 8999468878067320, 9151499299890900, 9308628430813520, 7820558614078804, 5746407707693024, 10406931337725588, 19078033852265400, 16438881466999418, 5186253752454259]
def S1_HC_den : ℤ := 18014398509481984
noncomputable def S1_HC (t : ℝ) : ℝ := poly1D S1_HC_cs t / (S1_HC_den : ℝ)
lemma S1_HC_den_pos : (0 : ℤ) < S1_HC_den := by unfold S1_HC_den; decide

lemma S1_HC_evalM (u v t : ℝ) :
    (S1_HC_den : ℝ) * S1_HC u = evalM u v t (poly1DToM S1_HC_cs) := by
  have hd : (0 : ℝ) < (S1_HC_den : ℝ) := by exact_mod_cast S1_HC_den_pos
  unfold S1_HC
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S1_Ba_cs : List ℤ := [-4826650339429874, 7131632086739398, 9384862777979072, -6302384243472354, -4030084957748175, -39206084097595840, -30341505834067476, -17638316150536272, 7325575198395930, 62592140594677872, 24358954327636060]
def S1_Ba_den : ℤ := 72057594037927936
noncomputable def S1_Ba (t : ℝ) : ℝ := poly1D S1_Ba_cs t / (S1_Ba_den : ℝ)
lemma S1_Ba_den_pos : (0 : ℤ) < S1_Ba_den := by unfold S1_Ba_den; decide

lemma S1_Ba_evalM (u v t : ℝ) :
    (S1_Ba_den : ℝ) * S1_Ba u = evalM u v t (poly1DToM S1_Ba_cs) := by
  have hd : (0 : ℝ) < (S1_Ba_den : ℝ) := by exact_mod_cast S1_Ba_den_pos
  unfold S1_Ba
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S1_Cb_cs : List ℤ := [-10529412663481036, 3664409108812584, 9161009991100948, 1872507304635272, -2647483529872506, 1259789269915405, 3052592027922555, 2903968488321108, 8587292999594654, 9824183729304096, 3488073398262047]
def S1_Cb_den : ℤ := 36028797018963968
noncomputable def S1_Cb (t : ℝ) : ℝ := poly1D S1_Cb_cs t / (S1_Cb_den : ℝ)
lemma S1_Cb_den_pos : (0 : ℤ) < S1_Cb_den := by unfold S1_Cb_den; decide

lemma S1_Cb_evalM (u v t : ℝ) :
    (S1_Cb_den : ℝ) * S1_Cb u = evalM u v t (poly1DToM S1_Cb_cs) := by
  have hd : (0 : ℝ) < (S1_Cb_den : ℝ) := by exact_mod_cast S1_Cb_den_pos
  unfold S1_Cb
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

private def S1_HA_ivs : List (ℤ × ℤ) := [(-49, -48)]

private theorem S1_HA_ok :
    (allIntervalsOK (minDiff S1_HA_den S1_HA_cs) 50 S1_HA_ivs &&
      chainOK (-49) (-48) S1_HA_ivs) = true := by decide +kernel


lemma S1_HA_le (t : ℝ) (ht_lo : (-(98 : ℝ) / 100) ≤ t) (ht_hi : t ≤ (-(96 : ℝ) / 100)) :
    S1_HA t ≤ rieszTwo t := by
  have hok := S1_HA_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 50 := by decide
  have hlo : ((-49 : ℤ) : ℝ) ≤ (50 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (50 : ℝ) * t ≤ ((-48 : ℤ) : ℝ) := by push_cast; linarith only [ht_hi]
  have ht1 : t < 1 := by linarith only [ht_hi]
  exact H_le_rieszTwo_of_chain S1_HA_den 50 (-49) (-48) S1_HA_cs S1_HA_ivs
    S1_HA_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S1_HB_ivs : List (ℤ × ℤ) := [(-6272, -4688), (-4688, -3896), (-3896, -3500), (-3500, -3104), (-3104, -2312), (-2312, -1520), (-1520, 64), (64, 856), (856, 1648), (1648, 3232), (3232, 4024), (4024, 4222), (4222, 4321), (4321, 4420), (4420, 4816), (4816, 6400)]

private theorem S1_HB_ok :
    (allIntervalsOK (minDiff S1_HB_den S1_HB_cs) 6400 S1_HB_ivs &&
      chainOK (-6272) (6400) S1_HB_ivs) = true := by decide +kernel


lemma S1_HB_le (t : ℝ) (ht_lo : (-(98 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S1_HB t ≤ rieszTwo t := by
  have hok := S1_HB_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 6400 := by decide
  have hlo : ((-6272 : ℤ) : ℝ) ≤ (6400 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (6400 : ℝ) * t ≤ ((6400 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S1_HB_den 6400 (-6272) (6400) S1_HB_cs S1_HB_ivs
    S1_HB_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S1_HC_ivs : List (ℤ × ℤ) := [(-6272, -5480), (-5480, -4688), (-4688, -3896), (-3896, -3104), (-3104, -1520), (-1520, -728), (-728, 64), (64, 1648), (1648, 2440), (2440, 3232), (3232, 3628), (3628, 3727), (3727, 3826), (3826, 4024), (4024, 4816), (4816, 6400)]

private theorem S1_HC_ok :
    (allIntervalsOK (minDiff S1_HC_den S1_HC_cs) 6400 S1_HC_ivs &&
      chainOK (-6272) (6400) S1_HC_ivs) = true := by decide +kernel


lemma S1_HC_le (t : ℝ) (ht_lo : (-(98 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S1_HC t ≤ rieszTwo t := by
  have hok := S1_HC_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 6400 := by decide
  have hlo : ((-6272 : ℤ) : ℝ) ≤ (6400 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (6400 : ℝ) * t ≤ ((6400 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S1_HC_den 6400 (-6272) (6400) S1_HC_cs S1_HC_ivs
    S1_HC_den_pos hdenI hok.1 hok.2 hlo hhi ht1

end Sphere.Work.M604
