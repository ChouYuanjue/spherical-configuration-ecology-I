import SphereTasks.Part4
import SphereWork.M436.Tree
import SphereWork.M436.Leaf
import SphereWork.M436.Loc

open scoped BigOperators
open Sphere.Tasks Sphere.Work.M436

namespace Sphere.Proofs

private lemma tail_nonneg {a x : ℝ} (ha : (0 : ℝ) ≤ a ∧ a ≤ 1 / 2) (hxgt : (2 : ℝ) / 5 < x) :
    0 ≤ objF a x := by
  have hU : 0 ≤ (3 * (1 + a) / 4 : ℝ) ^ 20 := by positivity
  have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith only [ha.1, ha.2]
  have hcos : 0 ≤ 1 + Real.cos (Real.pi * x) := by linarith only [Real.neg_one_le_cos (Real.pi * x)]
  have hV : 0 ≤ (3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * x)) / 4) ^ 20 := by positivity
  have hpigt : (314 : ℝ) / 100 < Real.pi := by linarith only [Real.pi_gt_d4]
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt : Real.sqrt 3 < (174 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have htail : 2 ≤ 20 * Real.pi / Real.sqrt 3 * (x - 1 / 3) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs3_pos]
    nlinarith only [hxgt, hpigt, hs3_lt]
  unfold objF
  linarith only [hU, hV, htail]

theorem verifiedM436 : M436 := by
  intro a x ha hx0
  have ha' : (0 : ℝ) ≤ a ∧ a ≤ 1 / 2 := by simpa [Set.mem_Icc] using ha
  have hobj : (2 : ℝ) ≤ (3 * (1 + a) / 4) ^ 20 +
      (3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * x)) / 4) ^ 20 +
      20 * Real.pi / Real.sqrt 3 * (x - 1 / 3) ↔ 0 ≤ objF a x := by
    unfold objF; constructor <;> intro h <;> linarith only [h]
  rw [hobj]
  by_cases hx25 : x ≤ 2 / 5
  · have hD : (D_nat : ℝ) = 20480 := by unfold D_nat; norm_num
    have ha_tree : (0 : ℝ) ≤ (D_nat : ℝ) * a ∧ (D_nat : ℝ) * a ≤ 10240 := by
      rw [hD]; constructor <;> linarith only [ha'.1, ha'.2]
    have hx_tree : (0 : ℝ) ≤ (D_nat : ℝ) * x ∧ (D_nat : ℝ) * x ≤ 8192 := by
      rw [hD]; constructor <;> linarith only [hx0, hx25]
    rcases tree_covers mainTree 0 10240 0 8192 a x ha_tree hx_tree mainTree_ok with ⟨ha1, ha2, hx1, hx2⟩ | hpos
    · exact loc_nonneg ⟨ha1, ha2⟩ ⟨hx1, hx2⟩
    · exact hpos
  · exact tail_nonneg ha' (lt_of_not_ge hx25)

end Sphere.Proofs
