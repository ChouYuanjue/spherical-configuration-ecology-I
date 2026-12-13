import SphereTasks.Part5
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM510 : M510 := by
  intro t
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have bound := Real.quadratic_le_exp_of_nonneg ht
    calc
      t^2 / (2 * (1+t)) ≤ t^2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      _ ≤ Real.exp t - 1 - t := by linarith
  · rw [abs_of_nonpos ht, div_le_iff₀ (by linarith)]
    let F := fun u : ℝ => (1-u)*Real.exp u + u^2/2
    have hF (u : ℝ) : HasDerivAt F (u*(1-Real.exp u)) u := by
      have derivative := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
        (Real.hasDerivAt_exp u)).add ((hasDerivAt_pow 2 u).div_const 2)
      convert derivative using 1
      · funext z
        rfl
      · dsimp [id]
        ring
    have mono : AntitoneOn F (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun u _ => (hF u).continuousAt.continuousWithinAt)
        (fun u _ => (hF u).differentiableAt.differentiableWithinAt)
      intro u hu
      have hu' : u < 0 := by simpa using hu
      rw [(hF u).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg hu'.le
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hu'.le))
    have h := mono (show t ∈ Set.Iic (0 : ℝ) from ht) (Set.mem_Iic.mpr le_rfl) ht
    simp [F] at h
    nlinarith

end Sphere.Proofs
