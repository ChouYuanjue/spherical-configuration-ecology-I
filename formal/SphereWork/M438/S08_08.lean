import SphereWork.M438.C08

namespace Sphere.Work.M438.S08_08

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C08

def tree : BTree := (.splitX 480000 (.splitQ 211840 (.splitR 497280 (.splitX 400000 (.splitQ 140480 .leaf (.splitR 425920 (.splitX 360000 (.splitQ 176160 (.splitR 390240 .leaf .leaf) (.splitR 390240 (.splitX 340000 .leaf (.splitQ 194000 .leaf .leaf)) (.splitX 340000 .leaf .leaf))) (.splitQ 176160 .leaf (.splitR 390240 (.splitX 380000 (.splitQ 194000 .leaf .leaf) .leaf) (.splitX 380000 .leaf .leaf)))) (.splitX 360000 (.splitQ 176160 .leaf (.splitR 461600 (.splitX 340000 .leaf .leaf) .leaf)) (.splitQ 176160 .leaf (.splitR 461600 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)))))) .leaf) (.splitX 400000 (.splitQ 140480 .leaf (.splitR 568640 (.splitX 360000 (.splitQ 176160 .leaf .leaf) (.splitQ 176160 .leaf .leaf)) (.splitX 360000 .leaf .leaf))) .leaf)) (.splitR 497280 (.splitX 400000 (.splitQ 283200 (.splitR 425920 (.splitX 360000 (.splitQ 247520 (.splitR 390240 (.splitX 340000 .leaf .leaf) (.splitX 340000 .leaf .leaf)) .leaf) (.splitQ 247520 (.splitR 390240 (.splitX 380000 (.splitQ 229680 (.splitR 372400 .leaf .leaf) .leaf) .leaf) (.splitX 380000 .leaf .leaf)) (.splitR 390240 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)))) (.splitX 360000 .leaf (.splitQ 247520 (.splitR 461600 (.splitX 380000 .leaf .leaf) .leaf) .leaf))) (.splitR 425920 (.splitX 360000 .leaf (.splitQ 318880 (.splitR 390240 .leaf .leaf) .leaf)) .leaf)) .leaf) (.splitX 400000 (.splitQ 283200 (.splitR 568640 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf))) .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 69120 354560 354560 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (69120 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 354560)
    (hr : (354560 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 8 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 69120 354560 354560 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S08_08
