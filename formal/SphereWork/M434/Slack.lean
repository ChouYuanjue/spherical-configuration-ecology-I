import SphereWork.M434.Scalar
open Real
namespace Sphere.M434Slack
open Sphere.M434Scalar

/-- The Jensen gap is a literal square after taking half-exponentials. -/
theorem mixed {s x y t : ℝ} (hs : 0 < s) (ht : -1 ≤ t) (ht' : t=(x+y)/2) :
    let D := exp (s*x)+exp (s*y)-2*(1+s*t+κ s*t^2)
    0 ≤ D ∧ (D=0 → x=y) := by
  dsimp only
  have e1 : exp (s*x/2)*exp (s*x/2)=exp (s*x) := by rw [←exp_add];congr 1;ring
  have e2 : exp (s*y/2)*exp (s*y/2)=exp (s*y) := by rw [←exp_add];congr 1;ring
  have e3 : exp (s*x/2)*exp (s*y/2)=exp (s*t) := by rw [←exp_add,ht'];congr 1;ring
  have H : (exp (s*x/2)-exp (s*y/2))^2=exp (s*x)+exp (s*y)-2*exp (s*t) := by
    rw [←e1,←e2,←e3];ring
  have h := pointwise hs ht
  constructor
  · linarith [sq_nonneg (exp (s*x/2)-exp (s*y/2))]
  · intro hg
    have eq : (exp (s*x/2)-exp (s*y/2))^2=0 := by
      linarith [sq_nonneg (exp (s*x/2)-exp (s*y/2))]
    have he := Real.exp_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp eq))
    have hxy : s*(x-y)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left hs.ne')

theorem pole {s r p : ℝ} (hs : 0 < s) (hrp : 2*r^2 ≤ 1+p) :
    let D := exp (s*p)-exp (-s)-2*s*exp (-s)*r^2
    0 ≤ D ∧ (D=0 → r=0 → p= -1) := by
  dsimp only
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*(1+p))) (exp_pos (-s)).le
  have h : exp (-s)*exp (s*(1+p))=exp (s*p) := by rw [←exp_add];congr 1;ring
  rw [h] at hh
  have hp := mul_le_mul_of_nonneg_left hrp (mul_nonneg hs.le (exp_pos (-s)).le)
  constructor
  · linarith only [hp,hh]
  · intro hd hr
    rw [hr] at hd
    have eq : exp (s*p)=exp (-s) := by linarith
    have := Real.exp_injective eq
    have hf : s*(p+1)=0 := by linarith
    linarith [(mul_eq_zero.mp hf).resolve_left hs.ne']

end Sphere.M434Slack
