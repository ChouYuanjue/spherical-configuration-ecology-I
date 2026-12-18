import SphereWork.M582.Augment
import SphereWork.M582.Circle

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def coord (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    Vec (Module.finrank ℝ V) ≃L[ℝ] V :=
  (Module.finBasis ℝ V).equivFun.symm.toContinuousLinearEquiv

lemma line_d (x v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

lemma line_zero {F : V → ℝ} (hF : ContDiff ℝ 2 F) (v : V) :
    HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F 0 v) 0 := by
  have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  exact ((hF.differentiable (by decide) _).hasFDerivAt).comp_hasDerivAt_of_eq 0 h (by simp)

lemma line_dd {F : V → ℝ} (hF : ContDiff ℝ 2 F) (x v : V) :
    HasDerivAt (deriv (fun t : ℝ => F (x+t • v))) (hessAt F x v) 0 := by
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have e : deriv (fun t : ℝ => F (x+t • v)) =
      fun t : ℝ => A (fderiv ℝ F (x+t • v)) := by
    funext t
    exact ((hF.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (line_d x v t)).deriv
  have h : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
  rw [e]
  exact (A.hasFDerivAt.comp x ((h.differentiable (by decide) x).hasFDerivAt)).comp_hasDerivAt_of_eq
    0 (line_d x v 0) (by simp)

lemma dd_zero {F : V → ℝ} (hF : ContDiff ℝ 2 F) (v : V) :
    HasDerivAt (deriv (fun t : ℝ => F (t • v))) (hessAt F 0 v) 0 := by
  simpa only [zero_add] using line_dd hF 0 v

lemma chain_dd {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    {c : ℝ → V} (hc : ContDiff ℝ 2 c) {Y v : V} (e : c 0 = Y) (d : HasDerivAt c v 0) :
    HasDerivAt (deriv (fun t => F (c t)))
      (hessAt F Y v + fderiv ℝ F Y (deriv (deriv c) 0)) 0 := by
  have eq : deriv (fun t => F (c t)) = fun t => fderiv ℝ F (c t) (deriv c t) := by
    funext t
    exact ((hF.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by decide) t).hasDerivAt).deriv
  rw [eq]
  have a : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have b : ContDiff ℝ 1 (deriv c) := hc.deriv'
  have t := ((a.differentiable (by decide) Y).hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).clm_apply
    (b.differentiable (by decide) 0).hasDerivAt
  simpa only [Function.comp_apply,e,d.deriv,hessAt] using t

end Sphere.Proofs.M582Work
