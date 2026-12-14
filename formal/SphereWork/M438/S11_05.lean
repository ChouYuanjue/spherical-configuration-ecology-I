import SphereWork.M438.C11

namespace Sphere.Work.M438.S11_05

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C11

def tree : BTree := (.splitR 378432 (.splitX 480000 (.splitQ 509216 (.splitR 247648 (.splitX 400000 (.splitQ 443824 (.splitR 182256 (.splitX 360000 (.splitQ 411128 (.splitR 149560 .leaf .leaf) (.splitR 149560 .leaf .leaf)) .leaf) (.splitX 360000 (.splitQ 411128 (.splitR 214952 (.splitX 340000 .leaf .leaf) .leaf) (.splitR 214952 .leaf .leaf)) (.splitQ 411128 (.splitR 214952 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)) (.splitR 214952 .leaf .leaf)))) (.splitR 182256 (.splitX 360000 .leaf .leaf) (.splitX 360000 .leaf .leaf))) .leaf) (.splitX 400000 (.splitQ 443824 (.splitR 313040 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitR 247648 (.splitX 400000 (.splitQ 574608 (.splitR 182256 (.splitX 360000 .leaf .leaf) (.splitX 360000 .leaf .leaf)) (.splitR 182256 .leaf .leaf)) .leaf) (.splitX 400000 .leaf .leaf))) .leaf) (.splitX 480000 (.splitQ 509216 (.splitR 509216 (.splitX 400000 .leaf .leaf) .leaf) .leaf) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 378432 640000 116864 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (378432 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 640000)
    (hr : (116864 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 11 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 11 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 378432 640000 116864 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S11_05
