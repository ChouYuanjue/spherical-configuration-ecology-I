/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Homogeneous.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Scaled

/-! # Weighted homogeneity of the limiting chart -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

private theorem leading_mul (r : ℝ) (z : Plane) (v : S) :
    leading ((0,r • z),r^2 • v) = r • leading ((0,z),v) := by
  simp only [leading,mode_smul]
  rw [smul_comm]

private theorem correction_mul (r : ℝ) (z : Plane) (v : S) :
    correction ((0,r • z),r^2 • v) = r^2 • correction ((0,z),v) := by
  funext i
  simp only [correction,velocity,mode_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,
    zero_smul,add_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),inv_one,one_smul,
    sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  module

theorem second_mul (r : ℝ) (z : Plane) (v : S) (i j : I) :
    second ((0,r • z),r^2 • v) i j = r^2 * second ((0,z),v) i j := by
  simp only [second,zero_mul,add_zero,leading_mul,correction_mul,secondEdge,edgeD,
    Pi.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

theorem scaled_mul (r : ℝ) (z : Plane) (v : S) :
    scaled ((0,r • z),r^2 • v) = r^4 * scaled ((0,z),v) := by
  change core ((0,r • z),r^2 • v) + 0 * _ = r^4*(core ((0,z),v) + 0 * _)
  simp only [zero_mul,add_zero,core,edgeSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [scaledEdge,tailTerm,point_zero,zero_mul,add_zero,leading_mul,correction_mul,
    secondEdge,crossEdge,q,edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

end
end Sphere.Proofs.M623
