import SphereWork.M438.C10

namespace Sphere.Work.M438.S10_05

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C10

def tree : BTree := (.splitR 372384 (.splitX 480000 (.splitQ 506192 (.splitR 238576 (.splitX 400000 (.splitQ 439288 (.splitR 171672 .leaf (.splitX 360000 (.splitQ 405836 (.splitR 205124 (.splitX 340000 .leaf .leaf) (.splitX 340000 .leaf .leaf)) (.splitR 205124 (.splitX 340000 .leaf .leaf) .leaf)) (.splitQ 405836 (.splitR 205124 .leaf (.splitX 380000 .leaf .leaf)) (.splitR 205124 .leaf (.splitX 380000 .leaf .leaf))))) (.splitR 171672 .leaf (.splitX 360000 (.splitQ 472740 (.splitR 205124 .leaf .leaf) .leaf) (.splitQ 472740 (.splitR 205124 .leaf .leaf) (.splitR 205124 .leaf .leaf))))) .leaf) (.splitX 400000 (.splitQ 439288 (.splitR 305480 (.splitX 360000 .leaf (.splitQ 405836 (.splitR 272028 (.splitX 380000 .leaf .leaf) .leaf) .leaf)) (.splitX 360000 .leaf .leaf)) (.splitR 305480 (.splitX 360000 .leaf .leaf) .leaf)) .leaf)) (.splitR 238576 (.splitX 400000 (.splitQ 573096 (.splitR 171672 (.splitX 360000 .leaf .leaf) (.splitX 360000 .leaf .leaf)) (.splitR 171672 .leaf .leaf)) .leaf) (.splitX 400000 .leaf .leaf))) .leaf) (.splitX 480000 (.splitQ 506192 (.splitR 506192 (.splitX 400000 .leaf .leaf) .leaf) .leaf) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 372384 640000 104768 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 10 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (372384 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 640000)
    (hr : (104768 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 10 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 10 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 10 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 10 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 10 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 372384 640000 104768 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S10_05
