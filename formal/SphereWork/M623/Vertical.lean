/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Vertical.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereTasks.Part6
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Invertibility from the quadratic restriction to one fibre -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

variable {A X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem dline (v : X) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ((0:A),t • v)) (0,v) r := by
  simpa only [one_smul] using
    (hasDerivAt_const r (0:A)).prodMk ((hasDerivAt_id' r).smul_const v)

private theorem grad_eq (f : A × X → ℝ) (g : A × X → X →L[ℝ] ℝ) (a : X → ℝ)
    (hg : ∀ y v, g y v = fderiv ℝ f y (0,v)) (hs : ∀ (v : X) (r : ℝ), f (0,r • v) = r^2*a v)
    (v : X) (r : ℝ) (hd : DifferentiableAt ℝ f (0,r • v)) :
    g (0,r • v) v = 2*r*a v := by
  rw [hg]
  have hu := hd.hasFDerivAt.comp_hasDerivAt r (dline (A := A) v r)
  have he : f ∘ (fun t : ℝ => ((0:A),t • v)) = fun t : ℝ => t^2*a v :=
    funext (hs v)
  rw [he] at hu
  have hh := (((hasDerivAt_id' r).pow 2).mul_const (a v))
  exact (hu.unique hh).trans (by ring)

private theorem hessian_eq (f : A × X → ℝ) (g : A × X → X →L[ℝ] ℝ) (a : X → ℝ)
    (hg : ∀ y v, g y v = fderiv ℝ f y (0,v)) (hs : ∀ (v : X) (r : ℝ), f (0,r • v) = r^2*a v)
    (hd : ∀ᶠ y in 𝓝 (0 : A × X), DifferentiableAt ℝ f y)
    (hG : DifferentiableAt ℝ g 0) (v : X) :
    fderiv ℝ g 0 (0,v) v = 2 * a v := by
  let p := fun t : ℝ => ((0:A),t • v)
  have hp : p 0 = 0 := by simp [p]
  have h₁ : HasFDerivAt g (fderiv ℝ g 0) (p 0) := by rw [hp]; exact hG.hasFDerivAt
  have hline : HasDerivAt p (0,v) 0 := dline v 0
  have h₂ := (h₁.comp_hasDerivAt 0 hline).clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [map_zero,add_zero,Function.comp_apply] at h₂
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by
    have h := hline.continuousAt.tendsto
    rw [hp] at h
    exact h
  have he : (fun t : ℝ => 2*t*a v) =ᶠ[𝓝 0] fun t => g (p t) v := by
    filter_upwards [ht.eventually hd] with t ht using (grad_eq f g a hg hs v t ht).symm
  have h₃ := ((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (a v)
  exact ((h₂.congr_of_eventuallyEq he).unique h₃).trans (by ring)

theorem positive_form_iso [FiniteDimensional ℝ X] (T : X →L[ℝ] (X →L[ℝ] ℝ))
    (h : ∀ v, v ≠ 0 → 0 < T v v) : T.IsInvertible := by
  have hi : Function.Injective T.toLinearMap := by
    intro x y he
    change T x = T y at he
    by_contra hne
    have hp := h (x-y) (sub_ne_zero.mpr hne)
    rw [map_sub T,he,sub_self] at hp
    exact lt_irrefl (0:ℝ) hp
  have he : Module.finrank ℝ X = Module.finrank ℝ (X →L[ℝ] ℝ) := by
    let e : Module.Dual ℝ X ≃ₗ[ℝ] X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    exact Subspace.dual_finrank_eq.symm.trans e.finrank_eq
  have hs : Function.Surjective T.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem vertical_test [FiniteDimensional ℝ X]
    (f : A × X → ℝ) (g : A × X → X →L[ℝ] ℝ) (a : X → ℝ)
    (hg : ∀ y v, g y v = fderiv ℝ f y (0,v)) (hs : ∀ (v : X) (r : ℝ), f (0,r • v) = r^2*a v)
    (hd : ∀ᶠ y in 𝓝 (0 : A × X), DifferentiableAt ℝ f y)
    (hG : DifferentiableAt ℝ g 0) (ha : ∀ v, v ≠ 0 → 0 < a v) :
    g 0 = 0 ∧ (fderiv ℝ g 0 ∘L ContinuousLinearMap.inr ℝ A X).IsInvertible := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have h₀ : DifferentiableAt ℝ f (0,(0:ℝ) • v) := by
      rw [zero_smul]
      exact hd.self_of_nhds
    have h := grad_eq f g a hg hs v 0 h₀
    rw [zero_smul,mul_zero,zero_mul] at h
    exact h
  · apply positive_form_iso
    intro v hv
    change 0 < fderiv ℝ g 0 (0,v) v
    rw [hessian_eq f g a hg hs hd hG]
    exact mul_pos zero_lt_two (ha v hv)

end
end Sphere.Proofs.M623
