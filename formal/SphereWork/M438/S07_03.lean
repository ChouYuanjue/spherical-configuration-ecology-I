import SphereWork.M438.C07

namespace Sphere.Work.M438.S07_03

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C07

def tree : BTree := (.splitX 400000 (.splitQ 266000 (.splitR 116400 .leaf (.splitX 360000 (.splitQ 228600 (.splitR 153800 .leaf (.splitX 340000 (.splitQ 209900 (.splitR 172500 .leaf .leaf) (.splitR 172500 .leaf (.splitX 330000 .leaf .leaf))) .leaf)) (.splitR 153800 .leaf (.splitX 340000 (.splitQ 247300 (.splitR 172500 .leaf (.splitX 330000 .leaf .leaf)) (.splitR 172500 .leaf (.splitX 330000 .leaf .leaf))) (.splitQ 247300 (.splitR 172500 .leaf .leaf) (.splitR 172500 .leaf .leaf))))) (.splitQ 228600 (.splitR 153800 .leaf (.splitX 380000 .leaf .leaf)) (.splitR 153800 .leaf (.splitX 380000 .leaf .leaf))))) (.splitR 116400 .leaf (.splitX 360000 (.splitQ 303400 (.splitR 153800 .leaf (.splitX 340000 (.splitQ 284700 (.splitR 172500 .leaf (.splitX 330000 .leaf .leaf)) (.splitR 172500 .leaf .leaf)) (.splitQ 284700 (.splitR 172500 .leaf .leaf) (.splitR 172500 .leaf .leaf)))) (.splitR 153800 .leaf (.splitX 340000 (.splitQ 322100 (.splitR 172500 .leaf .leaf) .leaf) (.splitQ 322100 .leaf .leaf)))) (.splitQ 303400 (.splitR 153800 .leaf (.splitX 380000 .leaf .leaf)) (.splitR 153800 .leaf (.splitX 380000 .leaf .leaf)))))) .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 191200 340800 41600 191200 320000 480000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (191200 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 340800)
    (hr : (41600 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 191200)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 480000) :
    remSum8 7 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 7 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 191200 340800 41600 191200 320000 480000 q r x hq hr hx ok

end Sphere.Work.M438.S07_03
