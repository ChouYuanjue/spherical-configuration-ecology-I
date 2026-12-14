import SphereWork.M604.Slab2_F

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

def S2_HA_cs : List ℤ := [42101709260114224, 62503219016166728, -50000809441544664, -64403241015493472, 71924307600150920, 26667936913880672, -18707117625794260, 54637128663005088, 21347262227293976, -7782512372705455, 7319705185603268]
def S2_HA_den : ℤ := 9007199254740992
noncomputable def S2_HA (t : ℝ) : ℝ := poly1D S2_HA_cs t / (S2_HA_den : ℝ)
lemma S2_HA_den_pos : (0 : ℤ) < S2_HA_den := by unfold S2_HA_den; decide

lemma S2_HA_evalM (u v t : ℝ) :
    (S2_HA_den : ℝ) * S2_HA u = evalM u v t (poly1DToM S2_HA_cs) := by
  have hd : (0 : ℝ) < (S2_HA_den : ℝ) := by exact_mod_cast S2_HA_den_pos
  unfold S2_HA
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S2_HB_cs : List ℤ := [4503563362662502, 4504666883840448, 4493930083274134, 4471699448648992, 4791146992108745, 5119744742748530, 2031490391892564, -1587439942677632, 7661976676365016, 18974425280346256, 10331177629976512]
def S2_HB_den : ℤ := 9007199254740992
noncomputable def S2_HB (t : ℝ) : ℝ := poly1D S2_HB_cs t / (S2_HB_den : ℝ)
lemma S2_HB_den_pos : (0 : ℤ) < S2_HB_den := by unfold S2_HB_den; decide

lemma S2_HB_evalM (u v t : ℝ) :
    (S2_HB_den : ℝ) * S2_HB u = evalM u v t (poly1DToM S2_HB_cs) := by
  have hd : (0 : ℝ) < (S2_HB_den : ℝ) := by exact_mod_cast S2_HB_den_pos
  unfold S2_HB
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S2_HC_cs : List ℤ := [9007052990949352, 9005038759394464, 9004444800750500, 9090278262220424, 9161535073881736, 8200076506917054, 6971967465415384, 10522844875387508, 16705472977788878, 13931037156912150, 4405082215907949]
def S2_HC_den : ℤ := 18014398509481984
noncomputable def S2_HC (t : ℝ) : ℝ := poly1D S2_HC_cs t / (S2_HC_den : ℝ)
lemma S2_HC_den_pos : (0 : ℤ) < S2_HC_den := by unfold S2_HC_den; decide

lemma S2_HC_evalM (u v t : ℝ) :
    (S2_HC_den : ℝ) * S2_HC u = evalM u v t (poly1DToM S2_HC_cs) := by
  have hd : (0 : ℝ) < (S2_HC_den : ℝ) := by exact_mod_cast S2_HC_den_pos
  unfold S2_HC
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S2_Ba_cs : List ℤ := [-1419486401836301, 4092206379369455, 6766415747899687, 1955916123806338, -4063101223592920, -14405506505279592, -11336063853054584, -32856604543076796, -13683435235133236, 36716254706355384, 18668288654468724]
def S2_Ba_den : ℤ := 36028797018963968
noncomputable def S2_Ba (t : ℝ) : ℝ := poly1D S2_Ba_cs t / (S2_Ba_den : ℝ)
lemma S2_Ba_den_pos : (0 : ℤ) < S2_Ba_den := by unfold S2_Ba_den; decide

lemma S2_Ba_evalM (u v t : ℝ) :
    (S2_Ba_den : ℝ) * S2_Ba u = evalM u v t (poly1DToM S2_Ba_cs) := by
  have hd : (0 : ℝ) < (S2_Ba_den : ℝ) := by exact_mod_cast S2_Ba_den_pos
  unfold S2_Ba
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

def S2_Cb_cs : List ℤ := [-20747161952283480, 8328864360000860, 16830164821422076, 3904134874784406, -3766110415329486, 120261703439162, 1175328365245846, 6996140956617576, 22989784394308884, 21921607033396672, 6440273977870471]
def S2_Cb_den : ℤ := 72057594037927936
noncomputable def S2_Cb (t : ℝ) : ℝ := poly1D S2_Cb_cs t / (S2_Cb_den : ℝ)
lemma S2_Cb_den_pos : (0 : ℤ) < S2_Cb_den := by unfold S2_Cb_den; decide

lemma S2_Cb_evalM (u v t : ℝ) :
    (S2_Cb_den : ℝ) * S2_Cb u = evalM u v t (poly1DToM S2_Cb_cs) := by
  have hd : (0 : ℝ) < (S2_Cb_den : ℝ) := by exact_mod_cast S2_Cb_den_pos
  unfold S2_Cb
  rw [evalM_poly1DToM, mul_div_cancel₀ _ hd.ne']

private def S2_HA_ivs : List (ℤ × ℤ) := [(-48, -47)]

private theorem S2_HA_ok :
    (allIntervalsOK (minDiff S2_HA_den S2_HA_cs) 50 S2_HA_ivs &&
      chainOK (-48) (-47) S2_HA_ivs) = true := by decide +kernel


lemma S2_HA_le (t : ℝ) (ht_lo : (-(96 : ℝ) / 100) ≤ t) (ht_hi : t ≤ (-(94 : ℝ) / 100)) :
    S2_HA t ≤ rieszTwo t := by
  have hok := S2_HA_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 50 := by decide
  have hlo : ((-48 : ℤ) : ℝ) ≤ (50 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (50 : ℝ) * t ≤ ((-47 : ℤ) : ℝ) := by push_cast; linarith only [ht_hi]
  have ht1 : t < 1 := by linarith only [ht_hi]
  exact H_le_rieszTwo_of_chain S2_HA_den 50 (-48) (-47) S2_HA_cs S2_HA_ivs
    S2_HA_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S2_HB_ivs : List (ℤ × ℤ) := [(-768, -572), (-572, -474), (-474, -425), (-425, -376), (-376, -278), (-278, -180), (-180, 16), (16, 114), (114, 212), (212, 408), (408, 506), (506, 555), (555, 604), (604, 800)]

private theorem S2_HB_ok :
    (allIntervalsOK (minDiff S2_HB_den S2_HB_cs) 800 S2_HB_ivs &&
      chainOK (-768) (800) S2_HB_ivs) = true := by decide +kernel


lemma S2_HB_le (t : ℝ) (ht_lo : (-(96 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S2_HB t ≤ rieszTwo t := by
  have hok := S2_HB_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 800 := by decide
  have hlo : ((-768 : ℤ) : ℝ) ≤ (800 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (800 : ℝ) * t ≤ ((800 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S2_HB_den 800 (-768) (800) S2_HB_cs S2_HB_ivs
    S2_HB_den_pos hdenI hok.1 hok.2 hlo hhi ht1

private def S2_HC_ivs : List (ℤ × ℤ) := [(-384, -335), (-335, -286), (-286, -188), (-188, -90), (-90, -41), (-41, 8), (8, 106), (106, 204), (204, 253), (253, 302), (302, 400)]

private theorem S2_HC_ok :
    (allIntervalsOK (minDiff S2_HC_den S2_HC_cs) 400 S2_HC_ivs &&
      chainOK (-384) (400) S2_HC_ivs) = true := by decide +kernel


lemma S2_HC_le (t : ℝ) (ht_lo : (-(96 : ℝ) / 100) ≤ t) (ht1 : t < 1) :
    S2_HC t ≤ rieszTwo t := by
  have hok := S2_HC_ok
  simp only [Bool.and_eq_true] at hok
  have hdenI : (0 : ℤ) < 400 := by decide
  have hlo : ((-384 : ℤ) : ℝ) ≤ (400 : ℝ) * t := by push_cast; linarith only [ht_lo]
  have hhi : (400 : ℝ) * t ≤ ((400 : ℤ) : ℝ) := by push_cast; linarith only [ht1]
  exact H_le_rieszTwo_of_chain S2_HC_den 400 (-384) (400) S2_HC_cs S2_HC_ivs
    S2_HC_den_pos hdenI hok.1 hok.2 hlo hhi ht1

end Sphere.Work.M604
