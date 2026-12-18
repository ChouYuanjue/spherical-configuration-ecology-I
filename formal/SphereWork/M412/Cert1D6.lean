import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def R6c : List Int := [2743279286774608224, -50024940028203243969, 274611061535167359288, -400462180084016629956, 0, 0, 320000000000000000000]
def RL6_2c : List Int := [91606037780301666759, -178532776586017965969, 274611061535167359288, -400462180084016629956, 0, 0, 320000000000000000000]
def RL6_3c : List Int := [79212497270268178764, -161728497698940975969, 274611061535167359288, -400462180084016629956, 0, 0, 320000000000000000000]
def Z6_1c : List Int := [223320228483408337072731832836144494207822839, 68910764023667818339043429582170376855675515345683, 66695785166943180809386206912628028323842388680117, 33656934030952335983844942463188078308847832151361, 8971091089506040475224883559737887200000000000000, 1102330146945840267543972620412237120000000000000, 56437382251039752259876593855528480000000000000]
def Z6_2c : List Int := [59786648129844676685508639763807977285006213911, 222747358638800023574294793364267557735439416746667, 552419075870781581272631240536789199700634032504933, 319128291856740662426246278970828257453974216534489, 97463675101026131403359919582727395900000000000000, 13520213515697901056627706016189793640000000000000, 781471376047634011690602536289309060000000000000]
def Z6_3c : List Int := [76194302991985778664152117364020254840704808499, 225958331436414237699874169475555426294476307186903, 556977964253156279630122829003883452093082143360697, 341025173676856499776053973250042566325217676643901, 110471776371017482439460771653875047900000000000000, 16137174159315864329040686098245228840000000000000, 982182955089190832313625376855653860000000000000]

theorem R_6_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 6 R6c u := by
  have hlen : (bern1Z 6 R6c).length = 6+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 6 R6c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 6 R6c) 6 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 6 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 6 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL2_6_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 6 RL6_2c u := by
  have hlen : (bern1Z 6 RL6_2c).length = 6+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 6 RL6_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 6 RL6_2c) 6 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 6 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 6 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL3_6_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 6 RL6_3c u := by
  have hlen : (bern1Z 6 RL6_3c).length = 6+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 6 RL6_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 6 RL6_3c) 6 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 6 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 6 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z1_6_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 6 Z6_1c u := by
  have hlen : (bern1Z 6 Z6_1c).length = 6+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 6 Z6_1c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 6 Z6_1c) 6 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 6 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 6 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z2_6_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 6 Z6_2c u := by
  have hlen : (bern1Z 6 Z6_2c).length = 6+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 6 Z6_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 6 Z6_2c) 6 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 6 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 6 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z3_6_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 6 Z6_3c u := by
  have hlen : (bern1Z 6 Z6_3c).length = 6+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 6 Z6_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 6 Z6_3c) 6 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 6 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 6 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
