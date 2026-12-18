import SphereWork.M564.Strong

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

lemma both_move {X Y : Points 8} (ux : UnitPoints X) (uy : UnitPoints Y)
    (e : shape X = shape Y) (h : both Y = 0) : both X = 0 := by
  rw [← defect_zero,defect_formula ux]
  rw [← defect_zero,defect_formula uy] at h
  unfold shiftSum moment at *
  rwa [energy_shape _ e,energy_shape _ e]

/-- The two costs in M422 differ from their value at the reference point
by exactly the same quantity. Their difference therefore forces all the
lower-order squares to vanish. -/
lemma twist_both (h332 : M332) (h422 : M422) (t : ℝ) : both (twist t) = 0 := by
  have h := (defect_zero B).mpr (base_both h332)
  rw [defect_formula configured.2] at h
  rw [← defect_zero,defect_formula (twist_unit t)]
  obtain ⟨a,b⟩ := h422 (1/3) (π/4+t) (by norm_num) (by norm_num)
  unfold B at h ⊢
  unfold twist
  linarith only [h,a,b]

def undo (y : ℝ) := arccos (cos (π/4)+y) - π/4

lemma undo_zero : undo 0 = 0 := by
  rw [undo,add_zero,arccos_cos (by positivity) (by linarith [pi_pos]),sub_self]

lemma undo_lim : Tendsto undo (𝓝 0) (𝓝 0) := by
  have h : Continuous undo := by unfold undo; fun_prop
  simpa only [undo_zero] using h.tendsto 0

lemma undo_axis : ∀ᶠ y in 𝓝 (0:ℝ), axis (twist (undo y)) = y := by
  have h : Tendsto (fun y : ℝ => cos (π/4)+y) (𝓝 0) (𝓝 (cos (π/4))) := by
    simpa only [add_zero] using
      (show Continuous (fun y : ℝ => cos (π/4)+y) by fun_prop).tendsto 0
  have c : cos (π/4) ∈ Ioo (-1:ℝ) 1 := by
    rw [cos_pi_div_four]
    constructor <;> nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  filter_upwards [h.eventually (Ioo_mem_nhds c.1 c.2)] with y hy
  rw [axis_twist,undo,add_sub_cancel,Real.cos_arccos hy.1.le hy.2.le,add_sub_cancel_left]

def twist_cost (y : ℝ) := moment B 4 + 4*(1-1/3:ℝ)^4 * (2*(cos (π/4) + y)^2 - 1)^2

lemma fourth_twist (h422 : M422) (t : ℝ) :
    moment (twist t) 4 = twist_cost (axis (twist t)) := by
  have h := (h422 (1/3) (π/4+t) (by norm_num) (by norm_num)).1
  rw [Real.cos_two_mul] at h
  rw [twist_cost,axis_twist,add_sub_cancel]
  exact (sub_eq_iff_eq_add'.mp h)

lemma axis_survives : -sin (π/4) ≠ 0 := by
  rw [sin_pi_div_four]; exact neg_ne_zero.mpr (by positivity)

end Sphere.Proofs.M564Work
