import SphereWork.M438.C09

namespace Sphere.Work.M438.S09_06

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C09

def tree : BTree := (.splitR 364672 (.splitX 480000 (.splitQ 502336 (.splitR 227008 (.splitX 400000 (.splitQ 433504 (.splitR 158176 .leaf (.splitX 360000 (.splitQ 399088 (.splitR 192592 (.splitX 340000 .leaf .leaf) (.splitX 340000 .leaf (.splitQ 381880 .leaf .leaf))) (.splitR 192592 (.splitX 340000 .leaf .leaf) (.splitX 340000 .leaf .leaf))) (.splitQ 399088 (.splitR 192592 .leaf (.splitX 380000 (.splitQ 381880 .leaf .leaf) .leaf)) (.splitR 192592 .leaf (.splitX 380000 .leaf .leaf))))) (.splitR 158176 .leaf (.splitX 360000 (.splitQ 467920 (.splitR 192592 .leaf .leaf) (.splitR 192592 .leaf .leaf)) (.splitQ 467920 (.splitR 192592 .leaf (.splitX 380000 .leaf .leaf)) (.splitR 192592 .leaf .leaf))))) .leaf) (.splitX 400000 (.splitQ 433504 (.splitR 295840 (.splitX 360000 (.splitQ 399088 (.splitR 261424 (.splitX 340000 .leaf .leaf) .leaf) .leaf) (.splitQ 399088 (.splitR 261424 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)) (.splitR 261424 (.splitX 380000 .leaf .leaf) .leaf))) (.splitX 360000 .leaf .leaf)) (.splitR 295840 (.splitX 360000 .leaf .leaf) .leaf)) .leaf)) (.splitR 227008 (.splitX 400000 (.splitQ 571168 (.splitR 158176 .leaf (.splitX 360000 .leaf (.splitQ 536752 (.splitR 192592 .leaf .leaf) .leaf))) (.splitR 158176 .leaf .leaf)) .leaf) (.splitX 400000 .leaf .leaf))) .leaf) (.splitX 480000 (.splitQ 502336 (.splitR 502336 (.splitX 400000 .leaf .leaf) .leaf) .leaf) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 364672 640000 89344 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (364672 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 640000)
    (hr : (89344 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 9 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 9 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 364672 640000 89344 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S09_06
