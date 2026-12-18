/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Directional.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereTasks.Part6
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Repeated derivatives in fixed directions -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def dd (u : X) (f : X → ℝ) (x : X) : ℝ := fderiv ℝ f x u

def repeatD (u : X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | n+1 => dd u (repeatD u f n)

theorem dd_smooth (u : X) {f : X → ℝ} {x : X} {m n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f x) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (dd u f) x :=
  (hf.fderiv_right hm).clm_apply contDiffAt_const

theorem repeat_smooth (u : X) (k : ℕ) {f : X → ℝ} {x : X} {m n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f x) (hm : m+k ≤ n) :
    ContDiffAt ℝ m (repeatD u f k) x := by
  induction k generalizing m with
  | zero => simpa [repeatD] using hf.of_le (m := m) (by simpa using hm)
  | succ k ih =>
    rw [repeatD]
    exact dd_smooth u (ih (m := m+1) (by rw [add_assoc,add_comm (1 : ℕ∞ω)]; simpa using hm)) le_rfl

theorem dd_curve (u : X) {f : X → ℝ} {g : ℝ → X} {r : ℝ}
    (hf : DifferentiableAt ℝ f (g r)) (hg : HasDerivAt g u r) :
    HasDerivAt (f ∘ g) (dd u f (g r)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r hg

theorem repeat_curve {u : X} {g : ℝ → X} (hg : ∀ t, HasDerivAt g u t) (k : ℕ)
    {f : X → ℝ} {r : ℝ} (hf : ContDiffAt ℝ k f (g r)) :
    repeatD u f k (g r) = iteratedDeriv k (f ∘ g) r := by
  induction k generalizing r with
  | zero => simp [repeatD]
  | succ k ih =>
    have hdiff : ContDiffAt ℝ 1 (repeatD u f k) (g r) :=
      repeat_smooth u k hf (by simp [add_comm])
    have he : repeatD u f k ∘ g =ᶠ[𝓝 r] iteratedDeriv k (f ∘ g) := by
      have hl : ContDiffAt ℝ k f (g r) := hf.of_le (by simp)
      filter_upwards [(hg r).continuousAt.eventually (hl.eventually (by simp))]
        with t ht using ih ht
    rw [repeatD,iteratedDeriv_succ,← he.deriv_eq]
    exact (dd_curve u (hdiff.differentiableAt one_ne_zero) (hg r)).deriv.symm

private theorem dd_two (u v : X) {f : X → ℝ} {x : X} (hf : ContDiffAt ℝ 2 f x) :
    dd u (dd v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := h.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  unfold dd
  rw [hd.fderiv]
  simp

theorem dd_comm (u v : X) {f : X → ℝ} {x : X} (hf : ContDiffAt ℝ 2 f x) :
    dd u (dd v f) x = dd v (dd u f) x := by
  rw [dd_two u v hf,dd_two v u hf]
  exact hf.isSymmSndFDerivAt (by simp) u v

theorem dd_repeat (u v : X) (k : ℕ) {f : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ (k+1 : ℕ) f x) :
    dd u (repeatD v f k) x = repeatD v (dd u f) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h₂ : ContDiffAt ℝ 2 (repeatD v f k) x :=
      repeat_smooth v k hf (by push_cast; rw [add_comm 2,add_assoc]; norm_num)
    have h₁ : ContDiffAt ℝ (k+1 : ℕ) f x := hf.of_le (by simp)
    have he : dd u (repeatD v f k) =ᶠ[𝓝 x] repeatD v (dd u f) k := by
      filter_upwards [h₁.eventually (by simp)] with y hy using ih hy
    rw [repeatD,dd_comm u v h₂,repeatD]
    exact congrArg (fun l : X →L[ℝ] ℝ => l v) he.fderiv_eq

end
end Sphere.Proofs.M623
