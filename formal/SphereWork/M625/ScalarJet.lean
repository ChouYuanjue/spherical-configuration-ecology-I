/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/ScalarJet.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Only constants and sums of scalar jets are needed.
-/
import SphereWork.M625.Jet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/- Adapted from SphereWork/M615/ScalarJet.lean at 153f82e, @qq290637843 (PR #809), CC BY-NC 4.0. -/
namespace Sphere.Proofs.M625

open Filter
open scoped Topology

/-- Value and first two derivatives for a scalar coordinate curve. -/
structure ScalarJet (f : ℝ → ℝ) (c v a : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  val : f 0 = c
  first : deriv f 0 = v
  second : deriv (deriv f) 0 = a

private theorem differentiable_deriv {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    DifferentiableAt ℝ (deriv f) 0 :=
  h.deriv.differentiableAt

private theorem germ_deriv {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 (0:ℝ)] g) :
    deriv f 0 = deriv g 0 :=
  h.deriv_eq

theorem ScalarJet.const (c : ℝ) : ScalarJet (fun _ => c) c 0 0 := by
  refine ⟨analyticAt_const,rfl,by simp,?_⟩
  simp

theorem ScalarJet.add {f g : ℝ → ℝ} {c v a d w b : ℝ}
    (hf : ScalarJet f c v a) (hg : ScalarJet g d w b) :
    ScalarJet (fun x => f x+g x) (c+d) (v+w) (a+b) := by
  refine ⟨hf.analytic.add hg.analytic, by simp [hf.val,hg.val], ?_, ?_⟩
  · rw [← hf.first,← hg.first]
    exact (hf.analytic.differentiableAt.hasDerivAt.add hg.analytic.differentiableAt.hasDerivAt).deriv
  · have H : deriv (fun x => f x+g x) =ᶠ[𝓝 (0:ℝ)] (fun x => deriv f x+deriv g x) := by
      filter_upwards [hf.analytic.eventually_analyticAt,hg.analytic.eventually_analyticAt] with x he hk
      exact (he.differentiableAt.hasDerivAt.add hk.differentiableAt.hasDerivAt).deriv
    rw [germ_deriv H,← hf.second,← hg.second]
    exact ((differentiable_deriv hf.analytic).hasDerivAt.add
      (differentiable_deriv hg.analytic).hasDerivAt).deriv


end Sphere.Proofs.M625
