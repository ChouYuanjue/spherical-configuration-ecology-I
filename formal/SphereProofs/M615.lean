import SphereTasks.Part6
import SphereWork.M615.Chart
import SphereWork.M615.Trig

namespace Sphere.Proofs

open Sphere Sphere.Tasks M615Work Real
open scoped RealInnerProductSpace

private theorem accDot (i j : ℕ) (φ : ℝ) :
    ⟪chartAcc i φ, bipyramid (pentRingIndex j)⟫ =
      -4*ringRate i φ^2*cos (θ j-θ i) +
        4*responseCoefficient*sin (2*φ-4*θ i)*sin (θ j-θ i) := by
  rw [chartAcc, inner_add_left, real_inner_smul_left, real_inner_smul_left, ringAcc,
    real_inner_smul_left, ringPoint, ringPoint]
  simp [ringTangent,dotCoordinates,xyz,cos_sub,sin_sub]
  ring

private theorem sum_angle (i k : ℕ) : θ (i+k) = θ i + (k:ℝ)*step := by
  simp [θ, Nat.cast_add,add_mul]

theorem verifiedM615 (hM613 : M613) : M615 := by
  refine ⟨amplitudeBounds.1,amplitudeBounds.2,?_⟩
  intro W P h i k hk φ
  let n := i.val
  let d : ℝ := (k:ℝ)*step
  change iteratedDeriv 2 (fun r : ℝ =>
    ⟪pentChart (phaseLine φ r) (W (phaseLine φ r)) (pentRingIndex n),
      pentChart (phaseLine φ r) (W (phaseLine φ r)) (pentRingIndex (n+k))⟫) 0
      = 2*ringSecond n k φ
  rw [chartEdgeSecond hM613 h,
    ← real_inner_comm (bipyramid (pentRingIndex n)) (chartAcc (n+k) φ)]
  simp only [accDot, sum_angle]
  rw [show θ n+d-θ n=d by ring, show θ n-(θ n+d) = -d by ring, cos_neg,sin_neg]
  simp only [ringRate,sum_angle]
  have e := ringClosedForm n k hk φ
  dsimp only at e
  linear_combination 2*e

end Sphere.Proofs
