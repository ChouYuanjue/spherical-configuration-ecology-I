/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Uniform.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. We retain only the uniform neighborhood lemma.
-/
import SphereWork.M623.Identification
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Control of values and derivatives on a fixed interval -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

theorem uniform_param {q : Param → Prop} (hq : ∀ᶠ p in 𝓝 0, q p) (b : ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ c ∈ Icc (0:ℝ) b, q (param h c) := by
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hq
  have ht : Tendsto (fun h => param h b) (𝓝 0) (𝓝 0) := by
    have h := (show Continuous fun t => param t b by unfold param; fun_prop).tendsto 0
    rw [show param 0 b = 0 by simp [param]] at h
    exact h
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with h hh c hc
  apply hball
  refine lt_of_le_of_lt ?_ hh
  rw [dist_zero_right,dist_zero_right,Prod.norm_def,Prod.norm_def]
  exact max_le_max le_rfl (by
    change ‖c*h^6‖ ≤ ‖b*h^6‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hc.1,
      abs_of_nonneg (hc.1.trans hc.2)]
    exact mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _))


end
end Sphere.Proofs.M623
