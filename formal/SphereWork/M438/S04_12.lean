import SphereWork.M438.C04

namespace Sphere.Work.M438.S04_12

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C04

def tree : BTree := (.splitR 160000 (.splitX 480000 (.splitQ 80000 .leaf (.splitR 80000 .leaf (.splitX 400000 .leaf .leaf))) .leaf) (.splitX 480000 (.splitQ 80000 .leaf (.splitR 240000 (.splitX 400000 (.splitQ 120000 .leaf (.splitR 200000 (.splitX 360000 .leaf .leaf) (.splitX 360000 (.splitQ 140000 .leaf .leaf) .leaf))) .leaf) (.splitX 400000 (.splitQ 120000 .leaf (.splitR 280000 (.splitX 360000 (.splitQ 140000 .leaf .leaf) .leaf) (.splitX 360000 (.splitQ 140000 .leaf .leaf) .leaf))) .leaf))) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 0 160000 0 320000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 160000)
    (hr : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 320000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 4 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 0 160000 0 320000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S04_12
