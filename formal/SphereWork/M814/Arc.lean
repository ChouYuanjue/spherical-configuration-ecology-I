import SphereWork.M814.Rotation
import SphereWork.M814.Cubic
import SphereWork.M814.Shell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace Sphere.Work.M814
open Sphere Sphere.Tasks

def theta (v : ℝ) := Real.pi + 2 * Real.arctan v
def arcC (v : ℝ) := 4*(Real.cos (theta v))^3 - 3*Real.cos (theta v)

private lemma cross_cube (x y u v z t : ℝ) (hz : z^2 = 1-x*x-y*y)
    (ht : t^2 = 1-u*u-v*v) :
    2*((x*u+y*v+z*t)^3)+2*((x*u+y*v-z*t)^3) = cross3 x y u v := by
  calc _ = 4*(x*u+y*v)^3 + 12*(x*u+y*v)*z^2*t^2 := by ring
       _ = _ := by rw [hz,ht]; unfold cross3; ring

lemma moment_shell {v : ℝ} (hc : Configuration (designArc v)) :
    moment (designArc v) 3 = eval3
      (pCoords v 0).1 (pCoords v 0).2 (pCoords v 1).1 (pCoords v 1).2
      (pCoords v 2).1 (pCoords v 2).2 := by
  unfold moment
  rw [designArc_energy_eq _ hc]
  let x := fun i : ℕ => (pCoords v i).1
  let y := fun i : ℕ => (pCoords v i).2
  let z := fun i : ℕ => zCoord (x i, y i)
  have hh0 : ‖pairPoint (x 0) (y 0)‖ = 1 := by simpa [designArc,pCoords,x,y] using hc.2 1
  have hh1 : ‖pairPoint (x 1) (y 1)‖ = 1 := by simpa [designArc,pCoords,x,y] using hc.2 3
  have hh2 : ‖pairPoint (x 2) (y 2)‖ = 1 := by simpa [designArc,pCoords,x,y] using hc.2 5
  have a : z 0 ^ 2 = 1-x 0*x 0-y 0*y 0 := zCoord_sq_of_unit hh0
  have b : z 1 ^ 2 = 1-x 1*x 1-y 1*y 1 := zCoord_sq_of_unit hh1
  have c : z 2 ^ 2 = 1-x 2*x 2-y 2*y 2 := zCoord_sq_of_unit hh2
  have e10 := cross_cube (x 1) (y 1) (x 0) (y 0) (z 1) (z 0) b a
  have e20 := cross_cube (x 2) (y 2) (x 0) (y 0) (z 2) (z 0) c a
  have e21 := cross_cube (x 2) (y 2) (x 1) (y 1) (z 2) (z 1) c b
  unfold eval3
  rw [←e10, ←e20, ←e21]
  simp only [shellsR, shellEval, Int.cast_ofNat, Int.cast_one, one_mul, add_zero, centre3, x,y,z]
  ring

lemma shifted_angles (t : ℝ) :
    Real.cos (t + 2*Real.pi/3) = (-Real.cos t - Real.sqrt 3*Real.sin t)/2 ∧
    Real.sin (t + 2*Real.pi/3) = (Real.sqrt 3*Real.cos t - Real.sin t)/2 ∧
    Real.cos (t + 2*(2*Real.pi/3)) = (-Real.cos t + Real.sqrt 3*Real.sin t)/2 ∧
    Real.sin (t + 2*(2*Real.pi/3)) = (-Real.sqrt 3*Real.cos t - Real.sin t)/2 := by
  have c : Real.cos (2*Real.pi/3) = -1/2 := by
    rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three] <;> ring
  have s : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]
  have d : Real.cos (2*(2*Real.pi/3)) = -1/2 := by
    rw [show 2*(2*Real.pi/3) = Real.pi+Real.pi/3 by ring,Real.cos_add,Real.cos_pi,Real.sin_pi,Real.cos_pi_div_three] <;> ring
  have e : Real.sin (2*(2*Real.pi/3)) = -Real.sqrt 3/2 := by
    rw [show 2*(2*Real.pi/3) = Real.pi+Real.pi/3 by ring,Real.sin_add,Real.cos_pi,Real.sin_pi,Real.sin_pi_div_three] <;> ring
  rw [Real.cos_add,Real.sin_add,Real.cos_add,Real.sin_add,c,s,d,e]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

lemma moment_formula {v : ℝ} (hc : Configuration (designArc v)) :
    moment (designArc v) 3 = shellCubic (arcC v) := by
  rw [moment_shell hc]
  let t := theta v
  obtain ⟨c,s,d,e⟩ := shifted_angles t
  simp only [pCoords,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul,add_zero]
  change eval3 _ _ _ _ _ _ = shellCubic (4*(Real.cos t)^3-3*Real.cos t)
  change eval3 ((-1+Real.sqrt 14*Real.cos t)/6) (Real.sqrt 7*Real.sin t/3)
    ((-1+Real.sqrt 14*Real.cos (t+2*Real.pi/3))/6) (Real.sqrt 7*Real.sin (t+2*Real.pi/3)/3)
    ((-1+Real.sqrt 14*Real.cos (t+2*(2*Real.pi/3)))/6) (Real.sqrt 7*Real.sin (t+2*(2*Real.pi/3))/3) = _
  rw [c,s,d,e]
  apply eval3_rotations
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 14 by norm_num)]
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]
  · nlinarith [Real.sin_sq_add_cos_sq t]

end Sphere.Work.M814
