import SphereWork.M438.C12

namespace Sphere.Work.M438.S12_04

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C12

def tree : BTree := (.splitX 480000 (.splitQ 254992 (.splitR 511664 (.splitX 400000 (.splitQ 190824 (.splitR 447496 (.splitX 360000 (.splitQ 158740 .leaf (.splitR 415412 .leaf .leaf)) .leaf) (.splitX 360000 (.splitQ 158740 .leaf .leaf) .leaf)) (.splitR 447496 (.splitX 360000 (.splitQ 222908 (.splitR 415412 (.splitX 340000 .leaf .leaf) .leaf) .leaf) (.splitQ 222908 (.splitR 415412 (.splitX 380000 .leaf .leaf) .leaf) (.splitR 415412 .leaf .leaf))) (.splitX 360000 .leaf .leaf))) .leaf) (.splitX 400000 (.splitQ 190824 (.splitR 575832 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitR 511664 (.splitX 400000 (.splitQ 319160 (.splitR 447496 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf) (.splitX 400000 .leaf .leaf))) .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 126656 383328 383328 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (126656 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 383328)
    (hr : (383328 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 12 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 126656 383328 383328 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S12_04
