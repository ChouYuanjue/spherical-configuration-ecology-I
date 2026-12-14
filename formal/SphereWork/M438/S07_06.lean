import SphereWork.M438.C07

namespace Sphere.Work.M438.S07_06

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C07

def tree : BTree := (.splitX 480000 (.splitQ 191200 (.splitR 490400 (.splitX 400000 (.splitQ 116400 .leaf (.splitR 415600 (.splitX 360000 (.splitQ 153800 .leaf (.splitR 378200 (.splitX 340000 .leaf .leaf) (.splitX 340000 .leaf .leaf))) (.splitQ 153800 .leaf (.splitR 378200 .leaf .leaf))) (.splitX 360000 (.splitQ 153800 .leaf (.splitR 453000 (.splitX 340000 .leaf .leaf) .leaf)) (.splitQ 153800 .leaf (.splitR 453000 .leaf .leaf))))) .leaf) (.splitX 400000 (.splitQ 116400 .leaf (.splitR 565200 (.splitX 360000 (.splitQ 153800 .leaf .leaf) (.splitQ 153800 .leaf (.splitR 527800 .leaf .leaf))) (.splitX 360000 (.splitQ 153800 .leaf .leaf) (.splitQ 153800 .leaf .leaf)))) .leaf)) (.splitR 490400 (.splitX 400000 (.splitQ 266000 (.splitR 415600 (.splitX 360000 (.splitQ 228600 (.splitR 378200 (.splitX 340000 .leaf (.splitQ 209900 .leaf (.splitR 359500 .leaf .leaf))) (.splitX 340000 .leaf .leaf)) (.splitR 378200 (.splitX 340000 .leaf .leaf) .leaf)) (.splitQ 228600 (.splitR 378200 (.splitX 380000 (.splitQ 209900 (.splitR 359500 .leaf .leaf) (.splitR 359500 (.splitX 370000 .leaf .leaf) .leaf)) (.splitQ 209900 .leaf (.splitR 359500 .leaf .leaf))) (.splitX 380000 (.splitQ 209900 .leaf .leaf) (.splitQ 209900 .leaf .leaf))) (.splitR 378200 (.splitX 380000 (.splitQ 247300 (.splitR 359500 (.splitX 370000 .leaf .leaf) .leaf) (.splitR 359500 .leaf .leaf)) (.splitQ 247300 (.splitR 359500 (.splitX 390000 .leaf .leaf) .leaf) (.splitR 359500 (.splitX 390000 .leaf .leaf) .leaf))) (.splitX 380000 .leaf (.splitQ 247300 .leaf .leaf))))) (.splitX 360000 (.splitQ 228600 (.splitR 453000 (.splitX 340000 .leaf .leaf) .leaf) .leaf) (.splitQ 228600 (.splitR 453000 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)) (.splitR 453000 (.splitX 380000 .leaf .leaf) .leaf)))) (.splitR 415600 (.splitX 360000 (.splitQ 303400 (.splitR 378200 .leaf .leaf) .leaf) (.splitQ 303400 (.splitR 378200 (.splitX 380000 .leaf (.splitQ 284700 (.splitR 359500 .leaf .leaf) .leaf)) (.splitX 380000 .leaf .leaf)) (.splitR 378200 (.splitX 380000 .leaf .leaf) .leaf))) (.splitX 360000 .leaf .leaf))) (.splitQ 266000 (.splitR 415600 (.splitX 440000 (.splitQ 228600 (.splitR 378200 .leaf .leaf) (.splitR 378200 (.splitX 420000 .leaf .leaf) .leaf)) .leaf) (.splitX 440000 (.splitQ 228600 (.splitR 453000 .leaf .leaf) (.splitR 453000 .leaf .leaf)) .leaf)) (.splitR 415600 (.splitX 440000 (.splitQ 303400 (.splitR 378200 (.splitX 420000 .leaf .leaf) (.splitX 420000 .leaf .leaf)) (.splitR 378200 .leaf .leaf)) .leaf) (.splitX 440000 (.splitQ 303400 (.splitR 453000 .leaf .leaf) .leaf) .leaf)))) (.splitX 400000 (.splitQ 266000 (.splitR 565200 (.splitX 360000 .leaf (.splitQ 228600 (.splitR 527800 .leaf .leaf) .leaf)) .leaf) .leaf) (.splitQ 266000 (.splitR 565200 (.splitX 440000 (.splitQ 228600 (.splitR 527800 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))) .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 41600 340800 340800 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (41600 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 340800)
    (hr : (340800 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 7 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 41600 340800 340800 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S07_06
