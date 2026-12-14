import SphereWork.M438.C11

namespace Sphere.Work.M438.S11_04

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C11

def tree : BTree := (.splitX 480000 (.splitQ 247648 (.splitR 509216 (.splitX 400000 (.splitQ 182256 (.splitR 443824 (.splitX 360000 (.splitQ 149560 .leaf .leaf) .leaf) (.splitX 360000 .leaf .leaf)) (.splitR 443824 (.splitX 360000 (.splitQ 214952 (.splitR 411128 (.splitX 340000 .leaf .leaf) .leaf) .leaf) (.splitQ 214952 (.splitR 411128 (.splitX 380000 .leaf .leaf) .leaf) (.splitR 411128 (.splitX 380000 .leaf .leaf) .leaf))) (.splitX 360000 .leaf .leaf))) .leaf) (.splitX 400000 (.splitQ 182256 (.splitR 574608 (.splitX 360000 .leaf .leaf) .leaf) (.splitR 574608 (.splitX 360000 .leaf .leaf) .leaf)) .leaf)) (.splitR 509216 (.splitX 400000 (.splitQ 313040 (.splitR 443824 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf) (.splitX 400000 .leaf .leaf))) .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 116864 378432 378432 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (116864 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 378432)
    (hr : (378432 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 11 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 116864 378432 378432 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S11_04
