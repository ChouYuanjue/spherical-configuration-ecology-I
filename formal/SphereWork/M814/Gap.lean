import SphereWork.M814.Arc

noncomputable section
namespace Sphere.Work.M814
open Sphere Sphere.Tasks

lemma arcC_le_one (v : ℝ) : arcC v ≤ 1 := by
  rw [arcC, ← Real.cos_three_mul]
  exact Real.cos_le_one _

lemma arcC_zero : arcC 0 = -1 := by norm_num [arcC,theta]

lemma arcC_gap (v : ℝ) :
    1+arcC v = 2*v^2*(3-v^2)^2 / (1+v^2)^3 := by
  have h : Real.cos (theta v) = -(2/(1+v^2)-1) := by
    rw [theta,Real.cos_add,Real.cos_pi,Real.sin_pi,Real.cos_two_mul,Real.cos_sq_arctan]
    ring
  rw [arcC,h]
  field_simp
  ring

lemma arcRange_zero : arcRange 0 := ⟨le_rfl,by positivity⟩

def cubicRate : ℝ := 343/1296 * Real.sqrt 14

lemma cubicRate_pos : 0 < cubicRate := by unfold cubicRate; positivity

lemma cubic_gap_bound (h811 : M811) {v : ℝ} (hv : arcRange v) :
    cubicRate*v^2 ≤ moment (designArc v) 3 - moment (designArc 0) 3 := by
  rw [moment_formula (h811.2.1 _ hv).1, moment_formula (h811.2.1 _ arcRange_zero).1,arcC_zero]
  have hsq : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hle : v ≤ 1 := le_trans hv.2 ((div_le_one (by positivity)).mpr hsq)
  have h := gap_rational (v:=v) (by rw [abs_of_nonneg hv.1]; exact hle)
  rw [← arcC_gap v,add_comm] at h
  exact shellCubic_lower (arcC_le_one v) h

end Sphere.Work.M814
