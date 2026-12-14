import SphereWork.M438.C06

namespace Sphere.Work.M438.S06_09

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C06

def tree : BTree := .leaf

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 2176 321088 2176 321088 480000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (2176 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 321088)
    (hr : (2176 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 321088)
    (hx : (480000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 6 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 2176 321088 2176 321088 480000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S06_09
