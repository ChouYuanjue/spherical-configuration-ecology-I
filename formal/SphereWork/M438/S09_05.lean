import SphereWork.M438.C09

namespace Sphere.Work.M438.S09_05

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C09

def tree : BTree := (.splitX 480000 (.splitQ 227008 (.splitR 502336 (.splitX 400000 (.splitQ 158176 .leaf (.splitR 433504 (.splitX 360000 (.splitQ 192592 (.splitR 399088 (.splitX 340000 .leaf .leaf) (.splitX 340000 .leaf .leaf)) (.splitR 399088 (.splitX 340000 .leaf (.splitQ 209800 .leaf .leaf)) (.splitX 340000 .leaf .leaf))) (.splitQ 192592 .leaf (.splitR 399088 (.splitX 380000 (.splitQ 209800 .leaf .leaf) .leaf) (.splitX 380000 .leaf .leaf)))) (.splitX 360000 (.splitQ 192592 (.splitR 467920 .leaf .leaf) .leaf) (.splitQ 192592 .leaf (.splitR 467920 (.splitX 380000 .leaf .leaf) .leaf))))) .leaf) (.splitX 400000 (.splitQ 158176 .leaf (.splitR 571168 (.splitX 360000 .leaf (.splitQ 192592 .leaf .leaf)) .leaf)) .leaf)) (.splitR 502336 (.splitX 400000 (.splitQ 295840 (.splitR 433504 (.splitX 360000 (.splitQ 261424 (.splitR 399088 (.splitX 340000 .leaf .leaf) .leaf) .leaf) (.splitQ 261424 (.splitR 399088 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)) (.splitR 399088 (.splitX 380000 .leaf .leaf) .leaf))) (.splitX 360000 .leaf .leaf)) (.splitR 433504 (.splitX 360000 .leaf .leaf) .leaf)) .leaf) (.splitX 400000 .leaf .leaf))) .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 89344 364672 364672 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (89344 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 364672)
    (hr : (364672 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 9 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 89344 364672 364672 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S09_05
