import SphereWork.M438.C12

namespace Sphere.Work.M438.S12_05

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C12

def tree : BTree := (.splitR 383328 (.splitX 480000 (.splitQ 511664 (.splitR 254992 (.splitX 400000 (.splitQ 447496 (.splitR 190824 (.splitX 360000 (.splitQ 415412 (.splitR 158740 .leaf .leaf) (.splitR 158740 .leaf .leaf)) .leaf) (.splitX 360000 (.splitQ 415412 (.splitR 222908 (.splitX 340000 .leaf .leaf) .leaf) .leaf) (.splitQ 415412 (.splitR 222908 (.splitX 380000 .leaf .leaf) .leaf) (.splitR 222908 .leaf .leaf)))) (.splitR 190824 (.splitX 360000 (.splitQ 479580 (.splitR 158740 .leaf .leaf) .leaf) .leaf) (.splitX 360000 .leaf .leaf))) .leaf) (.splitX 400000 (.splitQ 447496 (.splitR 319160 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitR 254992 (.splitX 400000 (.splitQ 575832 (.splitR 190824 (.splitX 360000 .leaf .leaf) .leaf) (.splitR 190824 .leaf .leaf)) .leaf) (.splitX 400000 .leaf .leaf))) .leaf) (.splitX 480000 (.splitQ 511664 (.splitR 511664 (.splitX 400000 .leaf .leaf) .leaf) .leaf) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 383328 640000 126656 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (383328 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 640000)
    (hr : (126656 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 12 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 12 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 383328 640000 126656 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S12_05
