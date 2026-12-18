import SphereWork.M564.Calculus

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

private def part (u t : ℝ) := 2*(cos (π/4)+t*u)^2 - 1
private def slope (u t : ℝ) := 4*(cos (π/4)+t*u)*u
private def factor : ℝ := 4*(1-1/3:ℝ)^4

private lemma part0 (u : ℝ) : part u 0 = 0 := by
  rw [part,zero_mul,add_zero,← Real.cos_two_mul,show 2*(π/4)=π/2 by ring,cos_pi_div_two]

private lemma affine_d (u t : ℝ) :
    HasDerivAt (fun t => cos (π/4)+t*u) u t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const u).const_add (cos (π/4))

private lemma part_d (u t : ℝ) : HasDerivAt (part u) (slope u t) t := by
  have h := (((affine_d u t).pow 2).const_mul 2).sub_const 1
  convert h using 1
  · rfl
  unfold slope
  norm_num
  ring

private lemma cost_d (u t : ℝ) :
    HasDerivAt (fun t => twist_cost (t*u)) ((2*factor*part u t)*slope u t) t := by
  have h := (((part_d u t).pow 2).const_mul factor).const_add (moment B 4)
  convert h using 1
  · rfl
  norm_num
  ring

private lemma cost_dd (u : ℝ) :
    HasDerivAt (deriv (fun t => twist_cost (t*u))) (2*factor*(slope u 0)^2) 0 := by
  have e : deriv (fun t => twist_cost (t*u)) = fun t => (2*factor*part u t)*slope u t :=
    funext fun t => (cost_d u t).deriv
  have d : HasDerivAt (slope u) (4*u*u) 0 := ((affine_d u 0).const_mul 4).mul_const u
  rw [e]
  convert ((part_d u 0).const_mul (2*factor)).mul d using 1
  rw [part0]
  ring

namespace Coords
variable (C : Coords) (h332 : M332) (h422 : M422)
include h332 h422

private lemma cost_line (y : Vec 1) :
    (fun t : ℝ => C.P (t • (0,0,y))) =ᶠ[𝓝 0] fun t => twist_cost (t*y 0) := by
  have l : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0) := by
    simpa using (mul_d y 0).continuousAt.tendsto
  filter_upwards [l.eventually (C.pure h332 h422)] with t h
  change C.P (t • (0:Vec 8),t • (0:Vec 4),t • y) = _
  rw [smul_zero,smul_zero]; exact h.2

lemma P_flat (y : Vec 1) : fderiv ℝ C.P 0 (0,0,y) = 0 := by
  have d := (C.P_reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (mul_d ((0,0,y):Z) 0) (by simp)
  have h := d.unique ((cost_d _ 0).congr_of_eventuallyEq (C.cost_line h332 h422 y))
  rwa [part0,mul_zero,zero_mul] at h

lemma P_pos (y : Vec 1) (ne : y ≠ 0) : 0 < hessAt C.P 0 (0,0,y) := by
  have d := dd_zero C.P_reg ((0,0,y):Z)
  have e := d.unique ((cost_dd _).congr_of_eventuallyEq (C.cost_line h332 h422 y).deriv)
  have h : y 0 ≠ 0 := by
    intro z
    apply ne
    funext i
    exact (congrArg y (Subsingleton.elim i 0)).trans z
  rw [e]
  have hn : slope (y 0) 0 ≠ 0 := by
    rw [slope,zero_mul,add_zero,cos_pi_div_four]
    exact mul_ne_zero (by positivity) h
  exact mul_pos (show 0 < 2*factor by unfold factor; norm_num) (sq_pos_of_ne_zero hn)

end Coords

end Sphere.Proofs.M564Work
