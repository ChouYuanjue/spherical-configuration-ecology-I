/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Partial.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Directional
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth dependence and differentiation of radial coefficients -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def radial (k : ℕ) (F : X × ℝ → ℝ) (x : X) : ℝ :=
  iteratedDeriv k (fun r => F (x,r)) 0

theorem radial_eq {F : X × ℝ → ℝ} {x : X} (k : ℕ)
    (hf : ContDiffAt ℝ k F (x,0)) :
    radial k F x = repeatD (0,1) F k (x,0) := by
  have hu (t : ℝ) : HasDerivAt (fun r => (x,r)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact (repeat_curve hu k hf).symm

private theorem radial_germ {F : X × ℝ → ℝ} {x : X} (k : ℕ)
    (hf : ContDiffAt ℝ ∞ F (x,0)) :
    radial k F =ᶠ[𝓝 x] fun y => repeatD (0,1) F k (y,0) := by
  have hs : ContDiffAt ℝ k F (x,0) := hf.of_le (by simp)
  have ht : Tendsto (fun y : X => (y,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (hs.eventually (by simp))] with y hy using radial_eq k hy

theorem radial_smooth {F : X × ℝ → ℝ} {x : X} (k : ℕ)
    (hf : ContDiffAt ℝ ∞ F (x,0)) : ContDiffAt ℝ ∞ (radial k F) x := by
  have hd : ContDiffAt ℝ ∞ (repeatD (0,1) F k) (x,0) := repeat_smooth _ _ hf (by simp)
  have h : ContDiffAt ℝ ∞ (fun y : X => (y,(0:ℝ))) x := by fun_prop
  exact (hd.comp x h).congr_of_eventuallyEq (radial_germ k hf)

theorem radial_deriv (k : ℕ) {f : ℝ × ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ ∞ f (a,0)) :
    HasDerivAt (radial k f)
      (iteratedDeriv k (fun r => deriv (fun b => f (b,r)) a) 0) a := by
  have hd : ContDiffAt ℝ ∞ (repeatD (0,1) f k) (a,0) := repeat_smooth _ _ hf (by simp)
  have hx (r t : ℝ) : HasDerivAt (fun b => (b,r)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  have hy (t : ℝ) : HasDerivAt (fun r => (a,r)) (0,1) t :=
    (hasDerivAt_const t a).prodMk (hasDerivAt_id' t)
  have h := dd_curve (1,0) (g := fun b : ℝ => (b,(0:ℝ))) (hd.differentiableAt (by simp)) (hx 0 a)
  rw [dd_repeat (1,0) (0,1) k (hf.of_le (by simp))] at h
  have hv : ContDiffAt ℝ k (dd (1,0) f) (a,0) := dd_smooth _ hf (by simp)
  rw [repeat_curve hy k hv] at h
  have he : (fun r => deriv (fun b => f (b,r)) a) =ᶠ[𝓝 0]
      (dd (1,0) f ∘ fun r => (a,r)) := by
    have h₁ : ContDiffAt ℝ 1 f (a,0) := hf.of_le (by simp)
    filter_upwards [(hy 0).continuousAt.eventually (h₁.eventually (by simp))] with r hr
    exact (dd_curve (1,0) (g := fun b : ℝ => (b,r)) (hr.differentiableAt one_ne_zero) (hx r a)).deriv
  rw [he.iteratedDeriv_eq k]
  exact h.congr_of_eventuallyEq (radial_germ k hf)

theorem top_coefficient (k : ℕ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ k g 0) :
    iteratedDeriv k (fun r => r^k * g r) 0 = k.factorial * g 0 := by
  rw [iteratedDeriv_fun_mul (f := fun r : ℝ => r^k) (by fun_prop) hg]
  rw [Finset.sum_eq_single k]
  · rw [iteratedDeriv_fun_pow_zero]
    simp
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · intro h
    simp at h

end
end Sphere.Proofs.M623
