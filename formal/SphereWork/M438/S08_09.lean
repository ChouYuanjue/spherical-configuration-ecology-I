import SphereWork.M438.C08

namespace Sphere.Work.M438.S08_09

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C08

def tree : BTree := (.splitR 354560 (.splitX 480000 (.splitQ 497280 (.splitR 211840 (.splitX 400000 (.splitQ 425920 (.splitR 140480 .leaf (.splitX 360000 (.splitQ 390240 (.splitR 176160 .leaf (.splitX 340000 .leaf (.splitQ 372400 (.splitR 194000 .leaf .leaf) .leaf))) (.splitR 176160 .leaf (.splitX 340000 .leaf .leaf))) (.splitQ 390240 (.splitR 176160 .leaf (.splitX 380000 (.splitQ 372400 .leaf .leaf) .leaf)) (.splitR 176160 .leaf (.splitX 380000 .leaf .leaf))))) (.splitR 140480 .leaf (.splitX 360000 (.splitQ 461600 (.splitR 176160 .leaf (.splitX 340000 .leaf .leaf)) (.splitR 176160 .leaf .leaf)) (.splitQ 461600 (.splitR 176160 .leaf (.splitX 380000 .leaf .leaf)) (.splitR 176160 .leaf (.splitX 380000 .leaf .leaf)))))) .leaf) (.splitX 400000 (.splitQ 425920 (.splitR 283200 (.splitX 360000 (.splitQ 390240 (.splitR 247520 (.splitX 340000 .leaf .leaf) .leaf) (.splitR 247520 (.splitX 340000 .leaf .leaf) .leaf)) (.splitQ 390240 (.splitR 247520 (.splitX 380000 (.splitQ 372400 (.splitR 229680 .leaf .leaf) .leaf) .leaf) (.splitX 380000 .leaf .leaf)) (.splitR 247520 (.splitX 380000 .leaf .leaf) (.splitX 380000 .leaf .leaf)))) (.splitX 360000 .leaf (.splitQ 390240 .leaf .leaf))) (.splitR 283200 (.splitX 360000 .leaf (.splitQ 461600 (.splitR 247520 (.splitX 380000 .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf)) (.splitR 211840 (.splitX 400000 (.splitQ 568640 (.splitR 140480 .leaf (.splitX 360000 (.splitQ 532960 (.splitR 176160 .leaf .leaf) .leaf) (.splitQ 532960 (.splitR 176160 .leaf .leaf) .leaf))) (.splitR 140480 .leaf (.splitX 360000 .leaf .leaf))) .leaf) (.splitX 400000 (.splitQ 568640 (.splitR 283200 (.splitX 360000 .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) (.splitX 480000 (.splitQ 497280 (.splitR 497280 (.splitX 400000 .leaf .leaf) .leaf) .leaf) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 354560 640000 69120 640000 320000 640000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (354560 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 640000)
    (hr : (69120 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 640000)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 640000) :
    remSum8 8 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 354560 640000 69120 640000 320000 640000 q r x hq hr hx ok

end Sphere.Work.M438.S08_09
