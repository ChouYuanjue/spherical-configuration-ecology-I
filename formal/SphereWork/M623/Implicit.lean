/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Implicit.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Scaled
import SphereWork.M623.Vertical
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The regular stable equation in the scaled chart -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

theorem second_smul (f : ℝ → ℝ) (a : ℝ) (v : V) :
    secondVar f bipyramid (a • v) = a^2 * secondVar f bipyramid v := by
  simp only [secondVar,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

def force (y : Domain) : S →L[ℝ] ℝ :=
  fderiv ℝ scaled y ∘L ContinuousLinearMap.inr ℝ Key S

theorem force_smooth : ContDiffAt ℝ ∞ force 0 :=
  (scaled_smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

theorem scaled_diff : ∀ᶠ y in 𝓝 (0 : Domain), DifferentiableAt ℝ scaled y := by
  have ht : ContDiffAt ℝ 1 scaled 0 := scaled_smooth.of_le (by simp)
  exact (ht.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero

theorem force_regular (hm : M610) : force 0 = 0 ∧
    (fderiv ℝ force 0 ∘L ContinuousLinearMap.inr ℝ Key S).IsInvertible := by
  refine vertical_test scaled force (fun v : S => 2 * secondVar invOne bipyramid (v : V))
    (fun _ _ => rfl) ?_ scaled_diff (force_smooth.differentiableAt (by simp)) ?_
  · intro v r
    rw [scaled_vertical,second_smul]
    change (2:ℝ)^2 * secondVar invOne bipyramid (r • (v : V)) / 2 = _
    rw [second_smul]
    ring
  · intro v hv
    have h : (v : V) ≠ 0 := fun he => hv (Subtype.ext he)
    exact mul_pos zero_lt_two (hm.2.2.1 v v.property h)

def branch (hm : M610) : Key → S :=
  force_smooth.implicitFunction (by simp) (force_regular hm).2

theorem branch_zero (hm : M610) : branch hm 0 = 0 :=
  force_smooth.implicitFunction_apply_self _ _

theorem branch_smooth (hm : M610) : ContDiffAt ℝ ∞ (branch hm) 0 :=
  force_smooth.contDiffAt_implicitFunction _ _

theorem branch_unique (hm : M610) :
    ∀ᶠ y in 𝓝 (0 : Domain), force y = 0 ↔ branch hm y.1 = y.2 := by
  have h := force_smooth.eventually_apply_eq_iff_implicitFunction (by simp) (force_regular hm).2
  simp only [(force_regular hm).1] at h
  exact h

theorem branch_stationary (hm : M610) :
    ∀ᶠ x in 𝓝 (0 : Key), force (x,branch hm x) = 0 := by
  have h := force_smooth.eventually_apply_implicitFunction (by simp) (force_regular hm).2
  simp only [(force_regular hm).1] at h
  exact h

end
end Sphere.Proofs.M623
