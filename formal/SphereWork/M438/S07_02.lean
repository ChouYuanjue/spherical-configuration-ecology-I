import SphereWork.M438.C07

namespace Sphere.Work.M438.S07_02

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C07

def tree : BTree := (.splitR 191200 (.splitX 400000 (.splitQ 116400 .leaf (.splitR 116400 .leaf (.splitX 360000 (.splitQ 153800 .leaf (.splitR 153800 .leaf (.splitX 340000 .leaf .leaf))) .leaf))) .leaf) (.splitX 400000 (.splitQ 116400 .leaf (.splitR 266000 (.splitX 360000 (.splitQ 153800 .leaf (.splitR 228600 (.splitX 340000 (.splitQ 172500 .leaf (.splitR 209900 .leaf (.splitX 330000 .leaf .leaf))) .leaf) (.splitX 340000 (.splitQ 172500 .leaf (.splitR 247300 (.splitX 330000 .leaf .leaf) (.splitX 330000 .leaf .leaf))) (.splitQ 172500 .leaf (.splitR 247300 .leaf .leaf))))) (.splitQ 153800 .leaf (.splitR 228600 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)))) (.splitX 360000 (.splitQ 153800 .leaf (.splitR 303400 (.splitX 340000 (.splitQ 172500 .leaf (.splitR 284700 (.splitX 330000 .leaf .leaf) .leaf)) (.splitQ 172500 .leaf (.splitR 284700 .leaf .leaf))) (.splitX 340000 (.splitQ 172500 .leaf .leaf) (.splitQ 172500 .leaf .leaf)))) (.splitQ 153800 .leaf (.splitR 303400 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)))))) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 41600 191200 41600 340800 320000 480000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (41600 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 191200)
    (hr : (41600 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 340800)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 480000) :
    remSum8 7 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 41600 191200 41600 340800 320000 480000 q r x hq hr hx ok

end Sphere.Work.M438.S07_02
