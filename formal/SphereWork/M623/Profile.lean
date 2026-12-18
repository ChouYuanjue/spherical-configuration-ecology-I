/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Profile.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Stable

/-! # The smooth coefficient of the balancing exponential -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def weight (h : ℝ) : ℝ :=
  (Real.sqrt 5/2 * (1 - expNegInvGlue (h^2/(pentCos-pentFar))) -
    ((h^2/pentCos)⁻¹ * expNegInvGlue (h^2/pentCos)) / pentCos) /
    criticalD (expPot 2)

theorem weight_smooth : ContDiff ℝ ∞ weight := by
  have hg : ContDiff ℝ ∞ (fun x : ℝ => x⁻¹ * expNegInvGlue x) := by
    simpa using expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) Polynomial.X
  have hs := hg.comp (show ContDiff ℝ ∞ (fun h : ℝ => h^2/pentCos) by
    simp only [div_eq_mul_inv]; fun_prop)
  unfold weight
  simp only [Function.comp_def] at hs
  simp only [div_eq_mul_inv] at hs ⊢
  fun_prop

private theorem steep_deriv (L t : ℝ) :
    HasDerivAt (steepPent L) (L * steepPent L t) t := by
  convert (((hasDerivAt_id' t).sub_const pentCos).const_mul L).exp.div_const (L^5) using 1
  · rfl
  · unfold steepPent
    ring

private theorem steep_first (L : ℝ) : deriv (steepPent L) = fun t => L * steepPent L t :=
  funext fun t => (steep_deriv L t).deriv

private theorem steep_second (L : ℝ) :
    iteratedDeriv 2 (steepPent L) 0 = L * (L * steepPent L 0) := by
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,steep_first]
  exact ((steep_deriv L 0).const_mul L).deriv

theorem glue_eq {h d : ℝ} (hh : h ≠ 0) (hd : 0 < d) :
    expNegInvGlue (h^2/d) = Real.exp ((h^2)⁻¹ * (-d)) := by
  rw [expNegInvGlue,ite_eq_right (not_le.mpr (div_pos (sq_pos_of_ne_zero hh) hd))]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem balance_eq {h : ℝ} (hh : h ≠ 0) (c : ℝ) :
    balancePent ((h^2)⁻¹) c = c*h^8*weight h := by
  have hp : 0 < pentCos := by change 0 < c1; unfold c1; linarith [r5_bounds.1]
  have hf : 0 < pentCos - pentFar := by
    change 0 < c1 - c2
    unfold c1 c2
    linarith [r5_pos]
  rw [balancePent,weight,glue_eq hh hf,glue_eq hh hp]
  have he : criticalD (steepPent ((h^2)⁻¹)) =
      -(h^8 * (Real.sqrt 5/2 * (1-Real.exp ((h^2)⁻¹ * (-(pentCos-pentFar)))) -
        ((h^2/pentCos)⁻¹ * Real.exp ((h^2)⁻¹ * (-pentCos))) / pentCos)) := by
    rw [criticalD,steep_second,steep_first]
    simp only [steepPent,sub_self,mul_zero,Real.exp_zero,zero_sub,neg_sub]
    field_simp
    ring
  rw [he]
  ring

end
end Sphere.Proofs.M623
