import SphereWork.M613.Equatorial

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Real
open scoped RealInnerProductSpace

def root5 : ℝ := sqrt 5
def sinStep : ℝ := sin step
def C1 : ℝ := (-1+root5)/4
def C2 : ℝ := (-1-root5)/4

theorem root5_sq : root5^2 = 5 := by unfold root5; exact sq_sqrt (by norm_num)

theorem cosStep : cos step = C1 := by
  rw [show step = 2*(π/5) by unfold step; ring,Real.cos_two_mul]
  have hh := sin_sq_add_cos_sq (π/5)
  rw [Real.cos_pi_div_five] at hh ⊢
  change _ = (-1+sqrt 5)/4
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith only [hh,hs]

theorem cosTwoStep : cos (2*step) = C2 := by
  rw [show 2*step = π-π/5 by unfold step; ring,Real.cos_pi_sub,Real.cos_pi_div_five]
  unfold C2 root5
  ring

theorem sinStep_sq : sinStep^2 = (5+root5)/8 := by
  have h := sin_sq_add_cos_sq step
  rw [cosStep] at h
  unfold C1 at h
  change sin step^2 = _
  nlinarith only [h,root5_sq]

theorem step_turn : 5*step = 2*π := by unfold step; ring

theorem theta_fin (i : Fin 5) :
    cos (θ i.val) = ![1,C1,C2,C2,C1] i ∧
    sin (θ i.val) = sinStep * ![0,1,2*C1,-2*C1,-1] i := by
  have h3 : 3*step = -(2*step)+2*π := by linarith [step_turn]
  have h4 : 4*step = -step+2*π := by linarith [step_turn]
  have h2s : sin (2*step) = 2*sinStep*C1 := by rw [sin_two_mul,cosStep]; rfl
  fin_cases i
  · norm_num [θ]
  · simpa [θ,sinStep] using cosStep
  · constructor
    · simpa [θ] using cosTwoStep
    · change sin (2*step) = sinStep * (2*C1)
      rw [h2s]
      ring
  · constructor
    · change cos (3*step) = C2
      rw [h3,cos_add_two_pi,cos_neg,cosTwoStep]
    · change sin (3*step) = sinStep * (-2*C1)
      rw [h3,sin_add_two_pi,sin_neg,h2s]; ring
  · constructor
    · change cos (4*step) = C1
      rw [h4,cos_add_two_pi,cos_neg,cosStep]
    · change sin (4*step) = sinStep * (-1)
      rw [h4,sin_add_two_pi,sin_neg]
      simp [sinStep]

/-- Store horizontal vectors in the basis (e₁, sin(2π/5)e₂, e₃). -/
def weightedDot (x y : ℝ × ℝ × ℝ) : ℝ :=
  x.1*y.1 + ((5+root5)/8)*x.2.1*y.2.1 + x.2.2*y.2.2

def weightedCoord (x : ℝ × ℝ × ℝ) : E :=
  xyz x.1 (sinStep*x.2.1) x.2.2

theorem weightedDot_eq (x y : ℝ × ℝ × ℝ) :
    ⟪weightedCoord x,weightedCoord y⟫ = weightedDot x y := by
  rw [dotCoordinates]
  simp [weightedCoord,weightedDot,xyz]
  linear_combination (x.2.1*y.2.1)*sinStep_sq

end Sphere.Proofs.M613Work
