import SphereWork.M438.C04

namespace Sphere.Work.M438.S04_09

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C04

def tree : BTree := (.splitR 160000 (.splitX 160000 (.splitQ 400000 (.splitR 80000 (.splitX 80000 .leaf .leaf) .leaf) (.splitR 80000 (.splitX 80000 .leaf .leaf) .leaf)) (.splitQ 400000 (.splitR 80000 .leaf (.splitX 240000 (.splitQ 360000 (.splitR 120000 .leaf .leaf) .leaf) (.splitQ 360000 (.splitR 120000 (.splitX 280000 .leaf .leaf) (.splitX 280000 .leaf (.splitQ 340000 (.splitR 140000 .leaf .leaf) .leaf))) (.splitR 120000 .leaf (.splitX 280000 .leaf .leaf))))) (.splitR 80000 .leaf (.splitX 240000 (.splitQ 440000 .leaf (.splitR 120000 .leaf .leaf)) (.splitQ 440000 (.splitR 120000 .leaf (.splitX 280000 .leaf .leaf)) (.splitR 120000 .leaf (.splitX 280000 .leaf .leaf))))))) (.splitX 160000 .leaf (.splitQ 400000 (.splitR 240000 (.splitX 240000 .leaf (.splitQ 360000 (.splitR 200000 (.splitX 280000 .leaf (.splitQ 340000 (.splitR 180000 .leaf .leaf) .leaf)) (.splitX 280000 .leaf .leaf)) (.splitR 200000 (.splitX 280000 .leaf .leaf) (.splitX 280000 .leaf .leaf)))) (.splitX 240000 .leaf (.splitQ 360000 (.splitR 280000 (.splitX 280000 .leaf .leaf) .leaf) .leaf))) (.splitR 240000 (.splitX 240000 .leaf (.splitQ 440000 (.splitR 200000 (.splitX 280000 .leaf .leaf) .leaf) (.splitR 200000 (.splitX 280000 .leaf .leaf) .leaf))) (.splitX 240000 .leaf .leaf)))))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr false tree 320000 480000 0 320000 0 320000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (320000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 480000)
    (hr : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 320000)
    (hx : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 320000) :
    remSum8 4 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 320000 480000 0 320000 0 320000 q r x hq hr hx ok

end Sphere.Work.M438.S04_09
