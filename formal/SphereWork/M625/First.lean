/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/First.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. This module is relocated to M625.
-/
import SphereWork.M625.Stable

/- Adapted from SphereWork/M615/First.lean at 153f82e, @qq290637843 (PR #809), CC BY-NC 4.0.
   Local version for the parameter-dependent M618 response. -/
namespace Sphere.Proofs.M625

open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology BigOperators

noncomputable section
variable {f : ℝ → ℝ}

private theorem sineCosineRotate (a : ℝ) (z : ℝ × ℝ) :
    phaseTurn a z = cos a • z + sin a • (-z.2,z.1) := by
  apply Prod.ext <;> simp [phaseTurn] <;> ring

private theorem linearHeight {W : ℝ × ℝ → Points 7} (z : ℝ × ℝ) (j : ℕ) :
    height (jet W 1 (phaseTurn (-2*θ j) z) (pentRingIndex 0)) =
      height (jet W 1 z (pentRingIndex 0))*cos (2*θ j) -
        height (jet W 1 (-z.2,z.1) (pentRingIndex 0))*sin (2*θ j) := by
  simp only [jetOneLinear, sineCosineRotate, height, map_add, map_smul]
  rw [show -2*θ j = -(2*θ j) by ring, cos_neg, sin_neg]
  simp
  ring

theorem verticalFirstZero {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (z : ℝ × ℝ) (j : ℕ) :
    height (jet W 1 z (pentRingIndex j)) = 0 := by
  let J := jet W 1 z
  let p : ℝ × ℝ := (height (J (pentRingIndex 0)), -height (jet W 1 (-z.2,z.1) (pentRingIndex 0)))
  have iden (k : ℕ) : criticalMode p (pentRingIndex k) =
      xyz 0 0 (height (J (pentRingIndex k))) := by
    rw [modePoint, show height (J (pentRingIndex k)) =
        height (jet W 1 (phaseTurn (-2*θ k) z) (pentRingIndex 0)) from ringHeightJet h 1 k z]
    rw [linearHeight]
    congr 1
    simp [p,J]
    ring
  have term_nonneg (i : Fin 7) : 0 ≤ ⟪J i, criticalMode p i⟫ := by
    by_cases hi : i.val < 2
    · simp [criticalMode, hi]
    · have hi' : i = pentRingIndex (i.val-2) := by
        apply Fin.ext
        change i.val = 2+(i.val-2)%5
        omega
      rw [hi', iden, dotCoordinates]
      simp [height,xyz]
      exact mul_self_nonneg _
  have hsum : (∑ i : Fin 7, ⟪J i,criticalMode p i⟫) = 0 := stableJet h 0 z p
  have ble : ⟪J (pentRingIndex j),criticalMode p (pentRingIndex j)⟫ ≤
      ∑ i : Fin 7, ⟪J i,criticalMode p i⟫ :=
    Finset.single_le_sum (fun i _ => term_nonneg i) (Finset.mem_univ _)
  rw [hsum,iden,dotCoordinates] at ble
  simp [xyz,height] at ble
  change height (J (pentRingIndex j)) = 0
  have hle : height (J (pentRingIndex j))*height (J (pentRingIndex j)) ≤ 0 := ble
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))

theorem equatorFirstZero {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (z : ℝ × ℝ) (j : ℕ) (k : Fin 3) :
    jet W 1 z (pentRingIndex j) k = 0 := by
  by_cases hk : k = 2
  · subst k
    exact verticalFirstZero h z j
  · exact horizontalFirstZero h z j k hk

end

end Sphere.Proofs.M625
