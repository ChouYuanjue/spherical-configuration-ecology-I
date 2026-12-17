import SphereTasks.Part4
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Real MeasureTheory Set
namespace Sphere.M434Scalar
noncomputable section

def K (x : ℝ) := ∫ u in (0:ℝ)..1, (1-u)*exp (u*x)
def κ (s : ℝ) := exp (-s)-1+s

theorem remainder (x : ℝ) : x^2*K x = exp x-1-x := by
  let F := fun u : ℝ => ((1-u)*x+1)*exp (u*x)
  have hd (u : ℝ) : HasDerivAt F (x^2*((1-u)*exp (u*x))) u := by
    dsimp [F]
    convert ((((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).mul_const x).add_const 1).mul
      (((hasDerivAt_id u).mul_const x).exp) using 1 <;> first | rfl | (dsimp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun u _ => hd u) (show IntervalIntegrable _ volume 0 1 from
      (by fun_prop : Continuous (fun u : ℝ => x^2*((1-u)*exp (u*x)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  simp [F] at h
  unfold K
  linarith [h]

theorem K_strict : StrictMono K := by
  intro x y hxy
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (by fun_prop) (by fun_prop)
  · intro u hu
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le hu.1.le))
      (sub_nonneg.mpr hu.2)
  · refine ⟨1/2,by constructor <;> norm_num,?_⟩
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (by norm_num))) (by norm_num)

theorem K_zero : K 0 = 1/2 := by
  simp only [K,mul_zero,exp_zero,mul_one]
  rw [intervalIntegral.integral_sub]
  · norm_num
  · exact continuous_const.intervalIntegrable _ _
  · exact continuous_id.intervalIntegrable _ _

theorem kappa_pos {s : ℝ} (hs : 0 < s) : 0 < κ s := by
  have h := Real.add_one_lt_exp (show -s ≠ 0 by linarith)
  unfold κ
  linarith

theorem kappa_lt {s : ℝ} (hs : 0 < s) : κ s < s^2/2 := by
  have h := K_strict (show -s < 0 by linarith)
  rw [K_zero] at h
  have eq := remainder (-s)
  unfold κ
  nlinarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos hs)]

theorem pointwise {s t : ℝ} (hs : 0 < s) (ht : -1 ≤ t) :
    1+s*t+κ s*t^2 ≤ exp (s*t) := by
  have h := K_strict.monotone (show -s ≤ s*t by nlinarith [mul_le_mul_of_nonneg_left ht hs.le])
  have hneg := remainder (-s)
  have hx := remainder (s*t)
  unfold κ
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg s) (sq_nonneg t)),
    congrArg (fun y : ℝ => y*t^2) hneg]

theorem balance {s : ℝ} (hs : 0 < s) : s*(1-exp (-s)) ≤ 2*κ s := by
  let g := fun x : ℝ => (x+2)*exp (-x)+x-2
  have hd (x : ℝ) : HasDerivAt g (1-(x+1)*exp (-x)) x := by
    dsimp [g]
    convert ((((hasDerivAt_id x).add_const 2).mul ((hasDerivAt_id x).neg.exp)).add
      (hasDerivAt_id x)).sub_const 2 using 1 <;> first | rfl | (dsimp; ring)
  have hm : Monotone g := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => by
      rw [(hd x).deriv, exp_neg]
      have he := Real.add_one_le_exp x
      have he' := (div_le_one (exp_pos x)).mpr he
      simpa [div_eq_mul_inv] using sub_nonneg.mpr he')
  have h := hm hs.le
  dsimp [g] at h
  simp only [neg_zero,exp_zero,zero_add,mul_one,add_zero,sub_self] at h
  unfold κ
  linarith

end
end Sphere.M434Scalar
