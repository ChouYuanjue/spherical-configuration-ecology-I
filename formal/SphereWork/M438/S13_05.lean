import SphereWork.M438.C13

namespace Sphere.Work.M438.S13_05

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C13

def tree : BTree := (.splitR 387328 (.splitX 480000 (.splitQ 513664 (.splitR 260992 (.splitX 400000 (.splitQ 450496 (.splitR 197824 (.splitX 360000 (.splitQ 418912 (.splitR 166240 .leaf (.splitX 340000 .leaf .leaf)) (.splitR 166240 .leaf .leaf)) .leaf) (.splitX 360000 (.splitQ 418912 (.splitR 229408 .leaf .leaf) .leaf) (.splitQ 418912 (.splitR 229408 (.splitX 380000 .leaf .leaf) .leaf) .leaf))) (.splitR 197824 (.splitX 360000 (.splitQ 482080 (.splitR 166240 .leaf .leaf) .leaf) .leaf) (.splitX 360000 .leaf .leaf))) .leaf) (.splitX 400000 (.splitQ 450496 (.splitR 324160 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitR 260992 (.splitX 400000 (.splitQ 576832 (.splitR 197824 (.splitX 360000 .leaf .leaf) .leaf) (.splitR 197824 .leaf .leaf)) .leaf) (.splitX 400000 .leaf .leaf))) .leaf) (.splitX 480000 (.splitQ 513664 (.splitR 513664 (.splitX 400000 .leaf .leaf) .leaf) .leaf) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 387328 640000 134656 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (387328 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 640000)
    (hr : (134656 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 13 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 13 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 387328 640000 134656 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S13_05
