/- The differentiable stereographic chart, strengthened to continuous derivatives.
   Adapted from SphereProofs/M867.lean by @ChouYuanjue (PR #758),
   fef74850325eb32afb32e7ed56f59e0de54aff0b, CC BY-NC 4.0. -/
import SphereWork.M866.Stereo
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

theorem chart_smooth : ContDiff ℝ 1 chartSeven := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i =>
    change ContDiff ℝ 1 (fun p : Params =>
      (1 + p.1 i ^ 2 + p.2 i ^ 2)⁻¹ •
        xyz (2*p.1 i) (2*p.2 i) (1-p.1 i ^ 2-p.2 i ^ 2))
    have hg : ContDiff ℝ 1 (fun p : Params => 1 + p.1 i ^ 2 + p.2 i ^ 2) := by fun_prop
    refine (hg.inv (fun p => ?_)).smul ?_
    · positivity
    apply (contDiff_piLp 2).mpr
    intro j
    fin_cases j <;> simp [xyz] <;> fun_prop

lemma coords_diff (p : Params) : DifferentiableAt ℝ coords (chartSeven p) := by
  have f (i : Fin 6) (j : Fin 3) : DifferentiableAt ℝ (fun X : P => X i.succ j) (chartSeven p) :=
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i.succ : P →L[ℝ] E)).differentiableAt
  have h (i : Fin 6) (j : Fin 3) :
      DifferentiableAt ℝ (fun X : P => X i.succ j / (1+X i.succ 2)) (chartSeven p) := by
    have dz : DifferentiableAt ℝ (fun X : P => 1 + X i.succ 2) (chartSeven p) :=
      (differentiableAt_const (1:ℝ)).add (f i 2)
    have hn : 1 + chartSeven p i.succ 2 ≠ 0 := by
      rw [chart_succ,denominator]
      positivity
    simp only [div_eq_mul_inv]
    have di : DifferentiableAt ℝ (fun X : P => (1 + X i.succ 2)⁻¹) (chartSeven p) :=
      dz.inv hn
    exact (f i j).mul di
  exact (differentiableAt_pi.mpr fun i => h i 0).prodMk (differentiableAt_pi.mpr fun i => h i 1)

lemma chart_injective (p : Params) : Function.Injective (fderiv ℝ chartSeven p) := by
  have e : coords ∘ chartSeven = id := funext coords_chart
  have h := ((coords_diff p).hasFDerivAt.comp p
    ((chart_smooth.differentiable one_ne_zero) p).hasFDerivAt).fderiv
  rw [e,fderiv_id] at h
  intro v w hv
  have eq := DFunLike.congr_fun h v
  rw [ContinuousLinearMap.comp_apply,hv] at eq
  exact eq.trans (DFunLike.congr_fun h w).symm

lemma along {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : Params → Z}
    {p : Params} (h : DifferentiableAt ℝ F p) (v : Params) :
    HasDerivAt (fun t : ℝ => F (p+t • v)) (fderiv ℝ F p v) 0 := by
  have d : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)

lemma point_deriv (p v : Params) (i : Fin 7) :
    HasDerivAt (fun t : ℝ => chartSeven (p+t • v) i) (fderiv ℝ chartSeven p v i) 0 :=
  hasDerivAt_pi.mp (along (chart_smooth.differentiable one_ne_zero p) v) i

end Sphere.Proofs.M866Work
