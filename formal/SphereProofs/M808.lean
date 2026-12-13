import SphereTasks.Part8AB

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

theorem verifiedM808 : M808 := by
  intro u v d hv hd hu
  let T := (1 + ‖v‖) / ‖d‖
  let F : ℝ → ℝ := fun t => ‖v + t • d‖
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have h0 : F 0 ≤ 1 := by simpa [F] using hv
  have h1 : 1 ≤ F T := by
    have ht : T * ‖d‖ = 1 + ‖v‖ :=
      div_mul_cancel₀ _ hdpos.ne'
    have htri := norm_sub_le (v + T • d) v
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT, ht] at htri
    dsimp [F]
    linarith
  have hcont : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hT hcont.continuousOn ⟨h0, h1⟩
  refine ⟨v + t • d, he, fun i => ?_⟩
  rw [inner_add_right, real_inner_smul_right]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 (hu i))

end Sphere.Proofs
