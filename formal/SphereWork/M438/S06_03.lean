import SphereWork.M438.C06

namespace Sphere.Work.M438.S06_03

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C06

def tree : BTree := (.splitQ 161632 (.splitR 480544 (.splitX 240000 (.splitQ 81904 .leaf (.splitR 400816 .leaf (.splitX 200000 .leaf .leaf))) (.splitQ 81904 .leaf (.splitR 400816 (.splitX 280000 (.splitQ 121768 .leaf .leaf) (.splitQ 121768 .leaf (.splitR 360952 .leaf .leaf))) (.splitX 280000 (.splitQ 121768 .leaf .leaf) (.splitQ 121768 .leaf .leaf))))) (.splitX 240000 (.splitQ 81904 .leaf (.splitR 560272 (.splitX 200000 .leaf .leaf) (.splitX 200000 (.splitQ 121768 (.splitR 600136 .leaf .leaf) (.splitR 600136 .leaf (.splitX 180000 (.splitQ 141700 .leaf .leaf) .leaf))) (.splitQ 121768 .leaf (.splitR 600136 .leaf .leaf))))) (.splitQ 81904 .leaf (.splitR 560272 (.splitX 280000 (.splitQ 121768 .leaf .leaf) (.splitQ 121768 .leaf .leaf)) (.splitX 280000 (.splitQ 121768 .leaf .leaf) (.splitQ 121768 .leaf .leaf)))))) (.splitR 480544 (.splitX 240000 .leaf (.splitQ 241360 (.splitR 400816 (.splitX 280000 .leaf (.splitQ 201496 (.splitR 360952 (.splitX 300000 .leaf .leaf) .leaf) .leaf)) (.splitX 280000 .leaf (.splitQ 201496 .leaf .leaf))) (.splitR 400816 (.splitX 280000 .leaf .leaf) .leaf))) (.splitX 240000 (.splitQ 241360 (.splitR 560272 .leaf (.splitX 200000 (.splitQ 201496 .leaf .leaf) .leaf)) .leaf) (.splitQ 241360 (.splitR 560272 (.splitX 280000 .leaf .leaf) .leaf) .leaf))))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr false tree 2176 321088 321088 640000 160000 320000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (2176 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 321088)
    (hr : (321088 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (160000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 320000) :
    remSum8 6 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 2176 321088 321088 640000 160000 320000 q r x hq hr hx ok

end Sphere.Work.M438.S06_03
