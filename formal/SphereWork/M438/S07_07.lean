import SphereWork.M438.C07

namespace Sphere.Work.M438.S07_07

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C07

def tree : BTree := (.splitR 340800 (.splitX 480000 (.splitQ 490400 (.splitR 191200 (.splitX 400000 (.splitQ 415600 (.splitR 116400 .leaf (.splitX 360000 (.splitQ 378200 (.splitR 153800 .leaf (.splitX 340000 .leaf .leaf)) (.splitR 153800 .leaf (.splitX 340000 .leaf .leaf))) (.splitQ 378200 (.splitR 153800 .leaf .leaf) .leaf))) (.splitR 116400 .leaf (.splitX 360000 (.splitQ 453000 (.splitR 153800 .leaf (.splitX 340000 .leaf .leaf)) (.splitR 153800 .leaf .leaf)) (.splitQ 453000 .leaf (.splitR 153800 .leaf .leaf))))) .leaf) (.splitX 400000 (.splitQ 415600 (.splitR 266000 (.splitX 360000 (.splitQ 378200 (.splitR 228600 (.splitX 340000 .leaf (.splitQ 359500 (.splitR 209900 .leaf .leaf) .leaf)) (.splitX 340000 .leaf .leaf)) (.splitR 228600 (.splitX 340000 .leaf .leaf) .leaf)) (.splitQ 378200 (.splitR 228600 (.splitX 380000 (.splitQ 359500 (.splitR 209900 .leaf (.splitX 370000 .leaf .leaf)) (.splitR 209900 .leaf .leaf)) (.splitQ 359500 .leaf .leaf)) (.splitX 380000 (.splitQ 359500 (.splitR 247300 (.splitX 370000 .leaf .leaf) .leaf) .leaf) (.splitQ 359500 (.splitR 247300 (.splitX 390000 .leaf .leaf) (.splitX 390000 .leaf .leaf)) (.splitR 247300 .leaf .leaf)))) (.splitR 228600 (.splitX 380000 (.splitQ 396900 (.splitR 209900 .leaf .leaf) .leaf) (.splitQ 396900 .leaf .leaf)) (.splitX 380000 .leaf (.splitQ 396900 .leaf .leaf))))) (.splitX 360000 (.splitQ 378200 .leaf .leaf) (.splitQ 378200 (.splitR 303400 (.splitX 380000 .leaf (.splitQ 359500 (.splitR 284700 .leaf .leaf) .leaf)) (.splitX 380000 .leaf .leaf)) (.splitR 303400 (.splitX 380000 .leaf .leaf) .leaf)))) (.splitR 266000 (.splitX 360000 (.splitQ 453000 (.splitR 228600 (.splitX 340000 .leaf .leaf) .leaf) .leaf) (.splitQ 453000 (.splitR 228600 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)) (.splitR 228600 (.splitX 380000 .leaf .leaf) .leaf))) (.splitX 360000 .leaf .leaf))) (.splitQ 415600 (.splitR 266000 (.splitX 440000 (.splitQ 378200 (.splitR 228600 .leaf (.splitX 420000 .leaf .leaf)) (.splitR 228600 .leaf .leaf)) .leaf) (.splitX 440000 (.splitQ 378200 (.splitR 303400 (.splitX 420000 .leaf .leaf) .leaf) (.splitR 303400 (.splitX 420000 .leaf .leaf) .leaf)) .leaf)) (.splitR 266000 (.splitX 440000 (.splitQ 453000 (.splitR 228600 .leaf .leaf) (.splitR 228600 .leaf .leaf)) .leaf) (.splitX 440000 (.splitQ 453000 .leaf .leaf) .leaf))))) (.splitR 191200 (.splitX 400000 (.splitQ 565200 (.splitR 116400 .leaf (.splitX 360000 (.splitQ 527800 (.splitR 153800 .leaf .leaf) (.splitR 153800 .leaf .leaf)) (.splitQ 527800 (.splitR 153800 .leaf .leaf) (.splitR 153800 .leaf .leaf)))) (.splitR 116400 .leaf (.splitX 360000 (.splitQ 602600 .leaf .leaf) (.splitQ 602600 .leaf .leaf)))) .leaf) (.splitX 400000 (.splitQ 565200 (.splitR 266000 (.splitX 360000 .leaf (.splitQ 527800 (.splitR 228600 .leaf .leaf) .leaf)) .leaf) .leaf) (.splitQ 565200 (.splitR 266000 (.splitX 440000 (.splitQ 527800 (.splitR 228600 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))) .leaf) (.splitX 480000 (.splitQ 490400 (.splitR 490400 (.splitX 400000 (.splitQ 415600 (.splitR 415600 (.splitX 360000 .leaf .leaf) .leaf) .leaf) (.splitQ 415600 (.splitR 415600 (.splitX 440000 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 340800 640000 41600 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (340800 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 640000)
    (hr : (41600 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 7 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 340800 640000 41600 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S07_07
