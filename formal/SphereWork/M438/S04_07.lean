import SphereWork.M438.C04

namespace Sphere.Work.M438.S04_07

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C04

def tree : BTree := (.splitQ 80000 .leaf (.splitR 560000 (.splitX 240000 (.splitQ 120000 .leaf .leaf) (.splitQ 120000 .leaf (.splitR 520000 (.splitX 280000 .leaf .leaf) .leaf))) (.splitX 240000 (.splitQ 120000 (.splitR 600000 .leaf (.splitX 200000 (.splitQ 100000 .leaf .leaf) .leaf)) (.splitR 600000 .leaf (.splitX 200000 (.splitQ 140000 .leaf .leaf) .leaf))) (.splitQ 120000 .leaf .leaf))))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr false tree 0 160000 480000 640000 160000 320000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 160000)
    (hr : (480000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (160000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 320000) :
    remSum8 4 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 0 160000 480000 640000 160000 320000 q r x hq hr hx ok

end Sphere.Work.M438.S04_07
