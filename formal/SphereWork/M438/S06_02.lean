import SphereWork.M438.C06

namespace Sphere.Work.M438.S06_02

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C06

def tree : BTree := (.splitR 480544 .leaf (.splitX 80000 (.splitQ 241360 (.splitR 560272 .leaf (.splitX 40000 (.splitQ 201496 (.splitR 600136 .leaf (.splitX 20000 (.splitQ 181564 (.splitR 620068 .leaf (.splitX 10000 (.splitQ 171598 (.splitR 630034 .leaf (.splitX 5000 (.splitQ 166615 (.splitR 635017 .leaf .leaf) .leaf) (.splitQ 166615 (.splitR 635017 .leaf .leaf) .leaf))) (.splitR 630034 .leaf .leaf)) (.splitQ 171598 (.splitR 630034 .leaf (.splitX 15000 (.splitQ 166615 .leaf .leaf) (.splitQ 166615 .leaf .leaf))) (.splitR 630034 .leaf .leaf)))) (.splitR 620068 .leaf .leaf)) (.splitQ 181564 (.splitR 620068 .leaf (.splitX 30000 (.splitQ 171598 (.splitR 630034 .leaf (.splitX 25000 (.splitQ 166615 .leaf .leaf) .leaf)) .leaf) (.splitQ 171598 (.splitR 630034 .leaf .leaf) .leaf))) (.splitR 620068 .leaf .leaf)))) (.splitR 600136 .leaf .leaf)) (.splitQ 201496 (.splitR 600136 .leaf (.splitX 60000 (.splitQ 181564 (.splitR 620068 .leaf (.splitX 50000 (.splitQ 171598 .leaf .leaf) (.splitQ 171598 .leaf .leaf))) .leaf) (.splitQ 181564 (.splitR 620068 .leaf .leaf) .leaf))) .leaf))) (.splitR 560272 .leaf .leaf)) (.splitQ 241360 (.splitR 560272 .leaf (.splitX 120000 (.splitQ 201496 (.splitR 600136 .leaf (.splitX 100000 (.splitQ 181564 (.splitR 620068 .leaf .leaf) .leaf) (.splitQ 181564 .leaf .leaf))) .leaf) (.splitQ 201496 (.splitR 600136 .leaf .leaf) .leaf))) .leaf)))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr false tree 161632 321088 321088 640000 0 160000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (161632 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 321088)
    (hr : (321088 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 160000) :
    remSum8 6 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 161632 321088 321088 640000 0 160000 q r x hq hr hx ok

end Sphere.Work.M438.S06_02
