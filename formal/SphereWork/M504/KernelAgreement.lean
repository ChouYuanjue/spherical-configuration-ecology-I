import SphereWork.M504.BranchHessian
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set Filter
open scoped Topology BigOperators RealInnerProductSpace

namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n k m : ℕ}

/-- An analytic extension is used only on the unit-tuple compactification.
At every actual noncolliding pair, the original force and curvature agree
with the extension; the unspecified value at one is never differentiated. -/
theorem derivative_agreement {f g : ℝ → ℝ} {c t : ℝ}
    (hf : ∀ u < 1, f u = c + g u) (hg : ContDiff ℝ 2 g) (ht : t < 1) :
    deriv f t = deriv g t ∧ iteratedDeriv 2 f t = iteratedDeriv 2 g t := by
  have hD (s : ℝ) (hs : s < 1) : deriv f s = deriv g s := by
    have he : f =ᶠ[𝓝 s] fun u => c + g u := by
      filter_upwards [Iio_mem_nhds hs] with u hu
      exact hf u hu
    have hd := ((hg.differentiable (by norm_num) s).hasDerivAt).const_add c
    exact (hd.congr_of_eventuallyEq he).deriv
  have ev : deriv f =ᶠ[𝓝 t] deriv g := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact hD u hu
  have eq2 (a : ℝ → ℝ) : iteratedDeriv 2 a = deriv (deriv a) := by
    rw [show (2:ℕ) = 1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
  exact ⟨hD t ht,by rw [eq2 f,eq2 g]; exact ev.deriv_eq⟩

theorem secondVar_agreement {f g : ℝ → ℝ} {c : ℝ} {Y v : Points n}
    (hf : ∀ u < 1, f u = c + g u) (hg : ContDiff ℝ 2 g) (hY : Configuration Y) :
    secondVar f Y v = secondVar g Y v := by
  unfold secondVar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have he := derivative_agreement hf hg (inner_lt_one hY (Finset.mem_filter.mp hj).2)
  rw [he.1,he.2]

theorem withNodes_agrees {f : ℝ → ℝ} {c : ℝ} {a w : Fin k → ℝ} (z : Vec m)
    (hf : ∀ u < 1, f u = c + finitePot a w u) :
    ∀ u < 1, withNodes f z u = c + shiftedKernel a w z u := by
  intro u hu
  rw [withNodes,hf u hu,shiftedKernel,add_assoc]
  rfl

theorem hessian_positive_at_base {f : ℝ → ℝ} {c : ℝ} {a w : Fin k → ℝ} {X : Points n}
    (hX : Configuration X) (hnd : Nondegenerate f X)
    (hf : ∀ u < 1, f u = c + finitePot a w u) :
    ∀ v : normalSpace X, v ≠ 0 → 0 < normalHess a w ((0:Vec m),0) v v := by
  have hf0 : ∀ u < 1, f u = c + shiftedKernel a w (0 : Vec m) u := by
    intro u hu
    simpa only [withNodes,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] using
      withNodes_agrees (0 : Vec m) hf u hu
  intro v hv
  have hv' : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  have hn := (mem_normalSpace.mp v.property).1
  have hp := hnd v.val hn (normal_not_rotational v.property hv')
  rw [normalHess_zero_eq_var hX.2, ← secondVar_agreement hf0
    ((shiftedKernel_smooth a w (0:Vec m)).of_le le_top) hX]
  exact hp

end Sphere.Proofs.M504Work
