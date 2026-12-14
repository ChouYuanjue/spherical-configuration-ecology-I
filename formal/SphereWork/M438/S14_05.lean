import SphereWork.M438.C14

namespace Sphere.Work.M438.S14_05

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C14

def tree : BTree := (.splitR 390656 (.splitX 480000 (.splitQ 515328 (.splitR 265984 (.splitX 400000 (.splitQ 452992 (.splitR 203648 (.splitX 360000 (.splitQ 421824 (.splitR 172480 .leaf (.splitX 340000 .leaf .leaf)) (.splitR 172480 .leaf .leaf)) .leaf) (.splitX 360000 .leaf (.splitQ 421824 (.splitR 234816 .leaf .leaf) .leaf))) (.splitR 203648 (.splitX 360000 (.splitQ 484160 (.splitR 172480 .leaf .leaf) .leaf) .leaf) (.splitX 360000 .leaf .leaf))) .leaf) (.splitX 400000 (.splitQ 452992 (.splitR 328320 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitR 265984 (.splitX 400000 (.splitQ 577664 (.splitR 203648 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.splitX 480000 (.splitQ 515328 (.splitR 515328 (.splitX 400000 .leaf .leaf) .leaf) .leaf) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 390656 640000 141312 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (390656 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 640000)
    (hr : (141312 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 14 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 390656 640000 141312 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S14_05
