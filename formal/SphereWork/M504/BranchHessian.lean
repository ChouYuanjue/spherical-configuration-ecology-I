import SphereWork.M504.Objective
import SphereWork.M504.Variation
import SphereWork.M504.Coercivity

noncomputable section
open Filter Set Metric
open scoped RealInnerProductSpace BigOperators Topology
namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n k m : ℕ}

def shiftedKernel (a w : Fin k → ℝ) (z : Vec m) (t : ℝ) : ℝ :=
  finitePot a w t + finitePot (nodes m) z t

theorem objective_kernel (a w : Fin k → ℝ) (z : Vec m) (Y : Points n) :
    objective a w z Y = Energy (dot (shiftedKernel a w z)) Y := by
  unfold objective
  rw [← energy_finitePot, ← energy_finitePot]
  simp only [Energy,dot,shiftedKernel,Finset.sum_add_distrib]

theorem shiftedKernel_smooth (a w : Fin k → ℝ) (z : Vec m) :
    ContDiff ℝ ⊤ (shiftedKernel a w z) := by
  unfold shiftedKernel finitePot expPot
  fun_prop

def normalHess {X : Points n} (a w : Fin k → ℝ) (p : Vec m × normalSpace X) :
    normalSpace X →L[ℝ] (normalSpace X →L[ℝ] ℝ) :=
  (fderiv ℝ (normalGrad a w) p).comp (ContinuousLinearMap.inr ℝ (Vec m) (normalSpace X))

theorem continuous_partial_fderiv {W N B : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : W × N → B} (hg : ContDiff ℝ 2 g) :
    Continuous (fun p : W × N => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ W N)) :=
  ((hg.fderiv_right (m:=1) (by norm_num)).clm_comp contDiff_const).continuous

private lemma line_velocity {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (v : N) (t : ℝ) : HasDerivAt (fun s : ℝ => s • v) v t := by
  simpa only [one_smul] using (hasDerivAt_id' t).smul_const v

set_option backward.isDefEq.respectTransparency false in
private lemma derivative_normal_line {X : Points n} (hX : UnitPoints X)
    (a w : Fin k → ℝ) (z : Vec m) (v : normalSpace X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => reduced a w (z,s • v))
      (normalGrad a w (z,t • v) v) t := by
  have h := (normalGrad_partial hX a w z (t • v)).comp_hasDerivAt t (line_velocity v t)
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private lemma derivative_grad_normal_line {X : Points n} (hX : UnitPoints X)
    (a w : Fin k → ℝ) (z : Vec m) (v : normalSpace X) :
    HasDerivAt (fun t : ℝ => normalGrad a w (z,t • v) v) (normalHess a w (z,0) v v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => (z,t • v)) ((0 : Vec m),v) 0 :=
    (hasDerivAt_const (0:ℝ) z).prodMk (line_velocity v 0)
  have hd := ((normalGrad_smooth (m:=m) hX a w).differentiable (by norm_num)
    (z,(0 : normalSpace X))).hasFDerivAt
  have hcomp := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h := hcomp.clm_apply (hasDerivAt_const (0:ℝ) v)
  simpa only [Function.comp_def,normalHess,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply,map_zero,add_zero] using h

theorem normalGrad_zero_eq_var {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ)
    (z : Vec m) (v : normalSpace X) :
    normalGrad a w (z,0) v = firstVar (shiftedKernel a w z) X v.val := by
  have h1 := derivative_normal_line hX a w z v 0
  rw [zero_smul] at h1
  have h2 := geo_firstVar ((shiftedKernel_smooth a w z).of_le le_top) hX
    (mem_normalSpace.mp v.property).1
  have eq (t : ℝ) : reduced a w (z,t • v) =
      Energy (dot (shiftedKernel a w z)) (geodesic X v.val t) := by
    rw [geodesic_normal_line hX,reduced,objective_kernel]
  simp_rw [eq] at h1
  exact h1.unique h2

theorem normalHess_zero_eq_var {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ)
    (z : Vec m) (v : normalSpace X) :
    normalHess a w (z,0) v v = secondVar (shiftedKernel a w z) X v.val := by
  have he : deriv (fun t : ℝ => Energy (dot (shiftedKernel a w z)) (geodesic X v.val t)) =
      (fun t : ℝ => normalGrad a w (z,t • v) v) := by
    funext t
    have h := derivative_normal_line hX a w z v t
    have eq (s : ℝ) : reduced a w (z,s • v) =
        Energy (dot (shiftedKernel a w z)) (geodesic X v.val s) := by
      rw [geodesic_normal_line hX,reduced,objective_kernel]
    simp_rw [eq] at h
    exact h.deriv
  have h2 := geo_secondVar ((shiftedKernel_smooth a w z).of_le le_top) hX
    (mem_normalSpace.mp v.property).1
  rw [he] at h2
  exact (derivative_grad_normal_line hX a w z v).unique h2

end Sphere.Proofs.M504Work
