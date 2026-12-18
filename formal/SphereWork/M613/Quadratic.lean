/- Shared bilinear coordinate expansion from M615 collaborator, cdb883f, CC BY-NC 4.0. -/
import SphereWork.M613.Jet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs.M613Work

/-- Resolve a diagonal bilinear expression into its three scalar coefficients. -/
theorem diagonalForm (B : (ℝ × ℝ) [×2]→L[ℝ] ℝ) (x y : ℝ) :
    B ![(x,y),(x,y)] =
       (B ![(1,0),(1,0)]) * x^2 +
       (B ![(1,0),(0,1)] + B ![(0,1),(1,0)]) * x*y +
       (B ![(0,1),(0,1)]) * y^2 := by
  have up0 (a b c : ℝ × ℝ) : Function.update ![a,b] 0 c = ![c,b] := by
    funext i
    fin_cases i <;> simp
  have up1 (a b c : ℝ × ℝ) : Function.update ![a,b] 1 c = ![a,c] := by
    funext i
    fin_cases i <;> simp
  have add0 (a b c : ℝ × ℝ) : B ![a+b,c] = B ![a,c] + B ![b,c] := by
    simpa only [up0] using B.map_update_add ![a,c] 0 a b
  have add1 (a b c : ℝ × ℝ) : B ![a,b+c] = B ![a,b] + B ![a,c] := by
    simpa only [up1] using B.map_update_add ![a,b] 1 b c
  have smul0 (r : ℝ) (a b : ℝ × ℝ) : B ![r • a,b] = r*B ![a,b] := by
    simpa only [up0, smul_eq_mul] using B.map_update_smul ![a,b] 0 r a
  have smul1 (r : ℝ) (a b : ℝ × ℝ) : B ![a,r • b] = r*B ![a,b] := by
    simpa only [up1, smul_eq_mul] using B.map_update_smul ![a,b] 1 r b
  rw [show (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) by simp]
  simp only [add0,add1,smul0,smul1]
  ring

/-- Two reflected nonaxis directions and the first axis determine a quadratic form. -/
theorem quadFromThree (a b c p u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : a = 0) (hp : a*u^2+b*u*v+c*v^2 = 2*p*u*v)
    (hm : a*u^2+b*u*(-v)+c*(-v)^2 = 2*p*u*(-v)) :
    ∀ x y : ℝ, a*x^2+b*x*y+c*y^2 = 2*p*x*y := by
  subst a
  have hc : c * v^2 = 0 := by linear_combination (hp+hm)/2
  have hcn : c = 0 := (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ hv)
  subst c
  have hb : (b-2*p)*(u*v) = 0 := by linear_combination hp
  have hbn : b = 2*p := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (mul_ne_zero hu hv))
  intro x y
  simp [hbn]

end Sphere.Proofs.M613Work
