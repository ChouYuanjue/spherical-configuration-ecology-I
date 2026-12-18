/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Hessian.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Use arbitrary analytic curves for the new inner-product formula.
-/
import SphereWork.M625.ScalarJet
import SphereWork.M625.Edges

noncomputable section
namespace Sphere.Proofs.M625
open Sphere.Tasks Filter
open scoped RealInnerProductSpace Topology

lemma ScalarJet.comp {u f : ℝ → ℝ} {c v a : ℝ}
    (h : ScalarJet u c v a) (hf : AnalyticAt ℝ f c) :
    ScalarJet (fun t => f (u t)) (f c) (deriv f c * v)
      (iteratedDeriv 2 f c * v^2 + deriv f c * a) := by
  have ha : AnalyticAt ℝ f (u 0) := h.val.symm ▸ hf
  refine ⟨ha.comp h.analytic,congrArg f h.val,?_,?_⟩
  · have e := (ha.differentiableAt.hasDerivAt.comp 0 h.analytic.differentiableAt.hasDerivAt).deriv
    rw [h.val,h.first] at e
    exact e
  · have e : deriv (fun t => f (u t)) =ᶠ[𝓝 0] fun t => deriv f (u t)*deriv u t := by
      filter_upwards [h.analytic.continuousAt.eventually ha.eventually_analyticAt,
        h.analytic.eventually_analyticAt] with x hx hy
      exact (hx.differentiableAt.hasDerivAt.comp x hy.differentiableAt.hasDerivAt).deriv
    rw [e.deriv_eq]
    have he := ((ha.deriv.differentiableAt.hasDerivAt.comp 0
      h.analytic.differentiableAt.hasDerivAt).mul h.analytic.deriv.differentiableAt.hasDerivAt).deriv
    simp only [Function.comp_apply,h.val,h.first,h.second] at he
    rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact he.trans (by ring)

lemma ScalarJet.sum {ι : Type} {u : ι → ℝ → ℝ} {c v a : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ScalarJet (u i) (c i) (v i) (a i)) :
    ScalarJet (fun t => ∑ i ∈ s, u i t) (∑ i ∈ s, c i) (∑ i ∈ s, v i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ScalarJet.const 0
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma inner_jet {f g : ℝ → E} {x y u v : E}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hx : f 0 = x) (hy : g 0 = y) (hu : HasDerivAt f u 0) (hv : HasDerivAt g v 0) :
    ScalarJet (fun t => ⟪f t,g t⟫) ⟪x,y⟫ (⟪u,y⟫+⟪x,v⟫)
      (⟪deriv (deriv f) 0,y⟫ + ⟪x,deriv (deriv g) 0⟫ + 2*⟪u,v⟫) := by
  refine ⟨dot_analytic hf hg,by rw [hx,hy],?_,?_⟩
  · rw [(hu.inner ℝ hv).deriv,hx,hy,add_comm]
  · have he : deriv (fun t => ⟪f t,g t⟫) =ᶠ[𝓝 0]
        fun t => ⟪f t,deriv g t⟫ + ⟪deriv f t,g t⟫ := by
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t ht ht'
      exact (ht.differentiableAt.hasDerivAt.inner ℝ ht'.differentiableAt.hasDerivAt).deriv
    rw [he.deriv_eq]
    have hd := ((hu.inner ℝ hg.deriv.differentiableAt.hasDerivAt).add
      (hf.deriv.differentiableAt.hasDerivAt.inner ℝ hv)).deriv
    rw [hx,hy,hu.deriv,hv.deriv] at hd
    exact hd.trans (by ring)

end Sphere.Proofs.M625
