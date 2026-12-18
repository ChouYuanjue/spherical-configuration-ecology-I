/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Balance.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Geometry

/-! # Division by h² for the balancing exponential -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def lowEdge (x : Chart) (i j : I) :=
  let u := ⟪bipyramid i,bipyramid j⟫
  let f := expPot 2
  deriv f u * second x i j +
    (first x i j + x.1.1 * second x i j)^2 * dslope (dslope f u) u (edge x i j)

def low (x : Chart) := edgeSum (lowEdge x)

private theorem divide (f : ℝ → ℝ) {u t a b h : ℝ} (he : t-u = h*(a+h*b)) :
    f t - f u = h * (deriv f u * a) +
      h^2 * (deriv f u * b + (a+h*b)^2 * dslope (dslope f u) u t) := by
  have h₁ := sub_smul_dslope f u t
  have h₂ := sub_smul_dslope (dslope f u) u t
  rw [smul_eq_mul,he] at h₁
  rw [smul_eq_mul,dslope_same,he] at h₂
  rw [← h₁,show dslope f u t = _ from (sub_eq_iff_eq_add.mp h₂.symm)]
  ring

theorem low_exact (x : Chart) :
    Energy (dot (expPot 2)) (point x) - Energy (dot (expPot 2)) bipyramid =
      x.1.1^2 * low x := by
  have hzero := stationary_all (expPot 2) (leading x) (mode_tangent _)
  conv_rhs =>
    rw [← zero_add (x.1.1^2 * _),
      show (0:ℝ) = x.1.1 * firstVar (expPot 2) bipyramid (leading x) by rw [hzero,mul_zero]]
  simp only [Energy,dot,firstVar,low,edgeSum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact divide (expPot 2) (edge_split x i j)

theorem low_smooth : ContDiff ℝ ∞ low := by
  unfold low edgeSum
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  let u := ⟪bipyramid i,bipyramid j⟫
  have hf : ∀ t, AnalyticAt ℝ (expPot 2) t := by
    intro t
    exact analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  have hg : ContDiff ℝ ∞ (dslope (dslope (expPot 2) u) u) :=
    contDiff_iff_contDiffAt.mpr fun t => (((hf t).dslope u).dslope u).contDiffAt
  have hs := second_smooth i j
  have ha := first_smooth i j
  have hh : ContDiff ℝ ∞ (fun x : Chart => x.1.1) := by fun_prop
  exact (contDiff_const.mul hs).add
    (((ha.add (hh.mul hs)).pow 2).mul (hg.comp (edge_smooth i j)))

private theorem low_edge_vertical (z : Plane) (v : S) (i j : I) :
    lowEdge ((0,z),v) i j - lowEdge ((0,z),0) i j =
      deriv (expPot 2) ⟪bipyramid i,bipyramid j⟫ *
        edgeD bipyramid ((2:ℝ) • (v : V)) i j := by
  simp only [lowEdge,edge_zero,first,second,secondEdge,edgeD,leading,correction,velocity,
    Pi.smul_apply,Submodule.coe_zero,Pi.zero_apply,zero_smul,add_zero,zero_mul,
    inner_sub_left,inner_sub_right,inner_zero_left,
    inner_zero_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem low_vertical (z : Plane) (v : S) : low ((0,z),v) = low ((0,z),0) := by
  have hv : inStableBlock (v : V) := v.property
  have ht : Tangent bipyramid ((2:ℝ) • (v : V)) := by
    intro i
    rw [Pi.smul_apply,real_inner_smul_right,hv.1.1 i,mul_zero]
  apply sub_eq_zero.mp
  conv_rhs => rw [← stationary_all (expPot 2) _ ht]
  simp only [low,edgeSum,firstVar,← Finset.sum_sub_distrib,low_edge_vertical]

theorem low_smul (r : ℝ) (z : Plane) (v : S) :
    low ((0,r • z),v) = r^2 * low ((0,z),0) := by
  rw [low_vertical]
  simp only [low,edgeSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [lowEdge,edge_zero,first,second,secondEdge,edgeD,leading,correction,velocity,
    Pi.smul_apply,Submodule.coe_zero,Pi.zero_apply,zero_smul,add_zero,zero_mul,
    mode_smul,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,inner_sub_left,inner_sub_right,inner_zero_left,inner_zero_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

end
end Sphere.Proofs.M623
