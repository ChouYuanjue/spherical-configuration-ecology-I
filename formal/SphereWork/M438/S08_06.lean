import SphereWork.M438.C08

namespace Sphere.Work.M438.S08_06

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C08

def tree : BTree := .leaf

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 211840 354560 211840 354560 400000 480000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (211840 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 354560)
    (hr : (211840 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 354560)
    (hx : (400000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 480000) :
    remSum8 8 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 211840 354560 211840 354560 400000 480000 q r x hq hr hx ok

end Sphere.Work.M438.S08_06
