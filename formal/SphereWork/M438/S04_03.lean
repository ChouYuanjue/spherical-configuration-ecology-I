import SphereWork.M438.C04

namespace Sphere.Work.M438.S04_03

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C04

def tree : BTree := (.splitX 80000 .leaf .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr false tree 80000 160000 480000 560000 0 160000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (80000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 160000)
    (hr : (480000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 560000)
    (hx : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 160000) :
    remSum8 4 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 80000 160000 480000 560000 0 160000 q r x hq hr hx ok

end Sphere.Work.M438.S04_03
