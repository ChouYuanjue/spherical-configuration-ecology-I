import SphereWork.M866.Chart
import SphereWork.M866.Rigidity

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

lemma chart_tangent (p v : Params) : Tangent (chartSeven p) (fderiv ℝ chartSeven p v) := by
  intro i
  have hd := point_deriv p v i
  have d := hd.inner ℝ hd
  have e (t : ℝ) : ⟪chartSeven (p+t • v) i,chartSeven (p+t • v) i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,chart_unit,one_pow]
  simp only [e,zero_smul,add_zero] at d
  have hz := d.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  rw [real_inner_comm (chartSeven p i) (fderiv ℝ chartSeven p v i)] at hz
  linarith

lemma edge_deriv (p v : Params) (e : ChordIndex 7) :
    HasDerivAt (fun t : ℝ => gramEdges (chartSeven (p+t • v)) e)
      (edgeVelocity (chartSeven p) (fderiv ℝ chartSeven p v) e) 0 := by
  have d := (point_deriv p v e.val.1).inner ℝ (point_deriv p v e.val.2)
  rw [zero_smul,add_zero,add_comm] at d
  exact d

theorem motion_zero {p v : Params} (hb : chartBounds7 p)
    (hr : FullRank (chartSeven p)) (hv : v.2 0 = 0)
    (h : edgeVelocity (chartSeven p) (fderiv ℝ chartSeven p v) = 0) :
    v = 0 := by
  apply chart_injective p
  rw [map_zero]
  apply rigid hr (chart_tangent p v) (chart_zero p) _ _ _ _ h
  · change 0 < stereo (p.1 0) (p.2 0) 0
    rw [st0]
    have hp : 0 < p.1 0 := by linarith [hb.2.1]
    positivity
  · change stereo (p.1 0) (p.2 0) 1 = 0
    rw [st1,hb.1,mul_zero,mul_zero]
  · have hz := point_deriv p v 0
    simp only [chart_zero] at hz
    exact hz.unique (hasDerivAt_const _ _)
  · let L : E →L[ℝ] ℝ := EuclideanSpace.proj 1
    have d := L.hasFDerivAt.comp_hasDerivAt 0 (point_deriv p v 1)
    have eq (t : ℝ) : L (chartSeven (p+t • v) 1) = 0 := by
      change stereo ((p+t • v).1 0) ((p+t • v).2 0) 1 = 0
      simp [st1,hb.1,hv]
    simp only [Function.comp_def,eq] at d
    exact d.unique (hasDerivAt_const _ _)

end Sphere.Proofs.M866Work
