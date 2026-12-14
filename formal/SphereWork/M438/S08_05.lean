import SphereWork.M438.C08

namespace Sphere.Work.M438.S08_05

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C08

def tree : BTree := (.splitR 283200 (.splitX 360000 (.splitQ 318880 (.splitR 247520 (.splitX 340000 (.splitQ 301040 (.splitR 229680 (.splitX 330000 .leaf .leaf) .leaf) (.splitR 229680 .leaf .leaf)) (.splitQ 301040 (.splitR 229680 (.splitX 350000 (.splitQ 292120 (.splitR 220760 .leaf .leaf) .leaf) (.splitQ 292120 (.splitR 220760 .leaf (.splitX 355000 .leaf .leaf)) (.splitR 220760 .leaf .leaf))) (.splitX 350000 .leaf (.splitQ 292120 (.splitR 238600 (.splitX 355000 .leaf .leaf) .leaf) (.splitR 238600 .leaf .leaf)))) (.splitR 229680 (.splitX 350000 .leaf (.splitQ 309960 .leaf .leaf)) (.splitX 350000 .leaf .leaf)))) (.splitX 340000 .leaf (.splitQ 301040 (.splitR 265360 (.splitX 350000 .leaf .leaf) (.splitX 350000 .leaf .leaf)) (.splitR 265360 (.splitX 350000 .leaf .leaf) .leaf)))) (.splitR 247520 (.splitX 340000 .leaf (.splitQ 336720 (.splitR 229680 (.splitX 350000 .leaf .leaf) (.splitX 350000 .leaf .leaf)) (.splitR 229680 .leaf .leaf))) (.splitX 340000 .leaf .leaf))) (.splitQ 318880 (.splitR 247520 (.splitX 380000 (.splitQ 301040 (.splitR 229680 (.splitX 370000 (.splitQ 292120 (.splitR 220760 .leaf (.splitX 365000 .leaf .leaf)) (.splitR 220760 .leaf .leaf)) .leaf) (.splitX 370000 (.splitQ 292120 (.splitR 238600 (.splitX 365000 .leaf .leaf) (.splitX 365000 .leaf .leaf)) (.splitR 238600 .leaf .leaf)) (.splitQ 292120 (.splitR 238600 .leaf (.splitX 375000 .leaf .leaf)) (.splitR 238600 .leaf .leaf)))) (.splitR 229680 (.splitX 370000 (.splitQ 309960 .leaf .leaf) .leaf) (.splitX 370000 (.splitQ 309960 .leaf .leaf) .leaf))) (.splitQ 301040 (.splitR 229680 .leaf (.splitX 390000 .leaf .leaf)) .leaf)) (.splitX 380000 (.splitQ 301040 (.splitR 265360 (.splitX 370000 (.splitQ 292120 (.splitR 256440 (.splitX 365000 .leaf .leaf) .leaf) .leaf) (.splitQ 292120 (.splitR 256440 .leaf .leaf) .leaf)) (.splitX 370000 .leaf .leaf)) (.splitR 265360 (.splitX 370000 .leaf .leaf) (.splitX 370000 .leaf .leaf))) (.splitQ 301040 (.splitR 265360 (.splitX 390000 .leaf .leaf) (.splitX 390000 .leaf .leaf)) (.splitR 265360 .leaf .leaf)))) (.splitR 247520 (.splitX 380000 (.splitQ 336720 (.splitR 229680 (.splitX 370000 .leaf .leaf) (.splitX 370000 .leaf .leaf)) (.splitR 229680 (.splitX 370000 .leaf .leaf) (.splitX 370000 .leaf .leaf))) .leaf) (.splitX 380000 (.splitQ 336720 (.splitR 265360 (.splitX 370000 .leaf .leaf) .leaf) .leaf) (.splitQ 336720 .leaf .leaf))))) (.splitX 360000 (.splitQ 318880 (.splitR 318880 (.splitX 340000 .leaf .leaf) .leaf) .leaf) (.splitQ 318880 (.splitR 318880 (.splitX 380000 (.splitQ 301040 (.splitR 301040 (.splitX 370000 .leaf .leaf) .leaf) .leaf) (.splitQ 301040 (.splitR 301040 .leaf .leaf) .leaf)) (.splitX 380000 .leaf .leaf)) (.splitR 318880 (.splitX 380000 .leaf .leaf) .leaf))))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 283200 354560 211840 354560 320000 400000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (283200 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 354560)
    (hr : (211840 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 354560)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 400000) :
    remSum8 8 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 283200 354560 211840 354560 320000 400000 q r x hq hr hx ok

end Sphere.Work.M438.S08_05
