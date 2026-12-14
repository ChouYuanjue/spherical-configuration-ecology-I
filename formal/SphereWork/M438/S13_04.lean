import SphereWork.M438.C13

namespace Sphere.Work.M438.S13_04

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C13

def tree : BTree := (.splitX 480000 (.splitQ 260992 (.splitR 513664 (.splitX 400000 (.splitQ 197824 (.splitR 450496 (.splitX 360000 (.splitQ 166240 .leaf (.splitR 418912 (.splitX 340000 .leaf .leaf) .leaf)) .leaf) (.splitX 360000 (.splitQ 166240 .leaf .leaf) .leaf)) (.splitR 450496 (.splitX 360000 (.splitQ 229408 .leaf .leaf) (.splitQ 229408 (.splitR 418912 (.splitX 380000 .leaf .leaf) .leaf) .leaf)) (.splitX 360000 .leaf .leaf))) .leaf) (.splitX 400000 (.splitQ 197824 (.splitR 576832 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitR 513664 (.splitX 400000 (.splitQ 324160 (.splitR 450496 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf) (.splitX 400000 .leaf .leaf))) .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 134656 387328 387328 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (134656 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 387328)
    (hr : (387328 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 13 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 134656 387328 387328 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S13_04
