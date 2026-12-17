import SphereTasks.Part8AB
import Mathlib.Tactic.Linarith

noncomputable section
namespace Sphere.Work.M814
open Sphere.Tasks

def shellCubic (C : ℝ) : ℝ := (-343 * C^2 + 343 * Real.sqrt 14 * C - 2429)/1296

lemma shellCubic_sub (C : ℝ) :
    shellCubic C - shellCubic (-1) = 343/1296 * (C+1) * (1+Real.sqrt 14-C) := by
  unfold shellCubic
  ring

lemma shellCubic_lower {C v : ℝ} (hC : C ≤ 1) (hgap : v^2 ≤ C+1) :
    (343/1296 * Real.sqrt 14) * v^2 ≤ shellCubic C - shellCubic (-1) := by
  rw [shellCubic_sub]
  have h₁ : (0 : ℝ) ≤ C+1 := le_trans (sq_nonneg v) hgap
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hC),
    mul_nonneg (Real.sqrt_nonneg 14) (sub_nonneg.mpr hgap)]

lemma gap_rational {v : ℝ} (hv : |v| ≤ 1) :
    v^2 ≤ (2*v^2*(3-v^2)^2)/(1+v^2)^3 := by
  have h := abs_le.mp hv
  have hsq : v^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1] : 0 ≤ 1+v)]
  have hva : (1+v^2)^3 ≤ 8 := by
    calc (1+v^2)^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
         _ = 8 := by norm_num
  have hvb : 4 ≤ (3-v^2)^2 := by nlinarith [sq_nonneg (1-v^2)]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hva),
             mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hvb)]

end Sphere.Work.M814
