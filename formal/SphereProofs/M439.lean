import SphereTasks.Part4
import SphereWork.M439.Tree

open scoped BigOperators
open Sphere.Tasks Sphere.Work.M439

namespace Sphere.Proofs

private lemma tail_large_x {q r x : ℝ} (hxgt : (54 : ℝ) / 100 < x) : 0 ≤ objF q r x := by
  have he24 : Even 24 := by decide
  have huq : 0 ≤ (3 * (1 - q) / 2 : ℝ) ^ 24 := he24.pow_nonneg _
  have hur : 0 ≤ (3 * (1 - r) / 2 : ℝ) ^ 24 := he24.pow_nonneg _
  have hv : 0 ≤ (3 * (1 + gapBase q r x + Real.sqrt (q * r)) / 4 : ℝ) ^ 24 := he24.pow_nonneg _
  have hpigt : (314 : ℝ) / 100 < Real.pi := by linarith only [Real.pi_gt_d4]
  have hlin : 3 ≤ 24 * Real.pi * (x - 1 / 2) := by nlinarith only [hxgt, hpigt]
  unfold objF
  linarith only [huq, hur, hv, hlin]

theorem verifiedM439 : M439 := by
  intro q r x hq hr hx0
  have hq' : (26 / 100 : ℝ) ≤ q ∧ q ≤ 1 := by
    have hm := Set.mem_Icc.mp hq
    exact ⟨by linarith only [hm.1], hm.2⟩
  have hr' : (26 / 100 : ℝ) ≤ r ∧ r ≤ 1 := by
    have hm := Set.mem_Icc.mp hr
    exact ⟨by linarith only [hm.1], hm.2⟩
  have hobj : (3 : ℝ) ≤ ((3 * (1 - q) / 2) ^ 24 + (3 * (1 - r) / 2) ^ 24) / 2 +
      2 * (3 * (1 + gapBase q r x + Real.sqrt (q * r)) / 4) ^ 24 + 24 * Real.pi * (x - 1 / 2) ↔ 0 ≤ objF q r x := by
    unfold objF; constructor <;> intro h <;> linarith only [h]
  rw [hobj]
  by_cases hx54 : x ≤ 54 / 100
  · have hD : (D_nat : ℝ) = 102400 := by unfold D_nat; norm_num
    have hq_box : (26624 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 102400 := by
      rw [hD]; constructor <;> linarith only [hq'.1, hq'.2]
    have hr_box : (26624 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 102400 := by
      rw [hD]; constructor <;> linarith only [hr'.1, hr'.2]
    by_cases hx5 : x ≤ 1 / 2
    · exact left_covers hq_box hr_box ⟨by rw [hD]; linarith only [hx0], by rw [hD]; linarith only [hx5]⟩
    · exact right_covers hq_box hr_box ⟨by rw [hD]; linarith only [not_le.mp hx5], by rw [hD]; linarith only [hx54]⟩
  · exact tail_large_x (lt_of_not_ge hx54)

end Sphere.Proofs
