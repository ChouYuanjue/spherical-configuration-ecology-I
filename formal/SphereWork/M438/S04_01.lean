import SphereWork.M438.C04

namespace Sphere.Work.M438.S04_01

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C04

def tree : BTree := (.splitX 160000 (.splitQ 80000 (.splitR 400000 (.splitX 80000 .leaf .leaf) (.splitX 80000 .leaf .leaf)) .leaf) (.splitQ 80000 .leaf (.splitR 400000 (.splitX 240000 (.splitQ 120000 .leaf .leaf) (.splitQ 120000 (.splitR 360000 (.splitX 280000 .leaf .leaf) .leaf) (.splitR 360000 (.splitX 280000 .leaf (.splitQ 140000 .leaf .leaf)) (.splitX 280000 .leaf .leaf)))) (.splitX 240000 (.splitQ 120000 .leaf .leaf) (.splitQ 120000 .leaf (.splitR 440000 (.splitX 280000 .leaf .leaf) (.splitX 280000 .leaf .leaf)))))))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr false tree 0 160000 320000 480000 0 320000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 160000)
    (hr : (320000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 480000)
    (hx : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 320000) :
    remSum8 4 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 0 160000 320000 480000 0 320000 q r x hq hr hx ok

end Sphere.Work.M438.S04_01
