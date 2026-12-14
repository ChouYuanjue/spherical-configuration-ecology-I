import SphereWork.M438.C04

namespace Sphere.Work.M438.S04_08

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C04

def tree : BTree := (.splitR 480000 (.splitX 160000 .leaf (.splitQ 240000 (.splitR 400000 (.splitX 240000 .leaf (.splitQ 200000 (.splitR 360000 (.splitX 280000 .leaf (.splitQ 180000 .leaf .leaf)) (.splitX 280000 .leaf .leaf)) (.splitR 360000 (.splitX 280000 .leaf .leaf) (.splitX 280000 .leaf .leaf)))) (.splitX 240000 .leaf (.splitQ 200000 (.splitR 440000 (.splitX 280000 .leaf .leaf) (.splitX 280000 .leaf .leaf)) .leaf))) (.splitR 400000 (.splitX 240000 .leaf (.splitQ 280000 (.splitR 360000 (.splitX 280000 .leaf .leaf) .leaf) .leaf)) (.splitX 240000 .leaf .leaf)))) (.splitX 160000 (.splitQ 240000 (.splitR 560000 .leaf (.splitX 80000 (.splitQ 200000 (.splitR 600000 .leaf (.splitX 40000 (.splitQ 180000 (.splitR 620000 .leaf (.splitX 20000 (.splitQ 170000 (.splitR 630000 .leaf (.splitX 10000 (.splitQ 165000 (.splitR 635000 .leaf (.splitX 5000 (.splitQ 162500 (.splitR 637500 .leaf .leaf) (.splitR 637500 .leaf .leaf)) (.splitQ 162500 (.splitR 637500 .leaf .leaf) .leaf))) (.splitR 635000 .leaf (.splitX 5000 (.splitQ 167500 .leaf .leaf) .leaf))) (.splitQ 165000 (.splitR 635000 .leaf (.splitX 15000 (.splitQ 162500 .leaf .leaf) .leaf)) (.splitR 635000 .leaf .leaf)))) (.splitR 630000 .leaf (.splitX 10000 (.splitQ 175000 (.splitR 635000 .leaf .leaf) .leaf) (.splitQ 175000 .leaf .leaf)))) (.splitQ 170000 (.splitR 630000 .leaf (.splitX 30000 (.splitQ 165000 (.splitR 635000 .leaf .leaf) .leaf) (.splitQ 165000 .leaf .leaf))) (.splitR 630000 .leaf .leaf)))) (.splitR 620000 .leaf (.splitX 20000 (.splitQ 190000 (.splitR 630000 .leaf .leaf) .leaf) (.splitQ 190000 (.splitR 630000 .leaf .leaf) .leaf)))) (.splitQ 180000 (.splitR 620000 .leaf (.splitX 60000 (.splitQ 170000 (.splitR 630000 .leaf (.splitX 50000 (.splitQ 165000 .leaf .leaf) .leaf)) (.splitR 630000 .leaf .leaf)) (.splitQ 170000 (.splitR 630000 .leaf .leaf) .leaf))) (.splitR 620000 .leaf .leaf)))) (.splitR 600000 .leaf (.splitX 40000 (.splitQ 220000 (.splitR 620000 .leaf .leaf) .leaf) .leaf))) (.splitQ 200000 (.splitR 600000 .leaf (.splitX 120000 (.splitQ 180000 (.splitR 620000 .leaf (.splitX 100000 (.splitQ 170000 .leaf .leaf) .leaf)) .leaf) (.splitQ 180000 .leaf .leaf))) (.splitR 600000 .leaf .leaf)))) (.splitR 560000 .leaf .leaf)) (.splitQ 240000 (.splitR 560000 (.splitX 240000 .leaf (.splitQ 200000 .leaf .leaf)) (.splitX 240000 (.splitQ 200000 (.splitR 600000 .leaf .leaf) .leaf) .leaf)) .leaf)))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr false tree 160000 320000 320000 640000 0 320000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (160000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 320000)
    (hr : (320000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 320000) :
    remSum8 4 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 160000 320000 320000 640000 0 320000 q r x hq hr hx ok

end Sphere.Work.M438.S04_08
