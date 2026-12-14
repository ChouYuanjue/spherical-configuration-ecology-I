import SphereWork.M438.C14

namespace Sphere.Work.M438.S14_03

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C14

def tree : BTree := .leaf

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 141312 390656 141312 390656 480000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (141312 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 390656)
    (hr : (141312 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 390656)
    (hx : (480000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 14 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 14 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 141312 390656 141312 390656 480000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S14_03
