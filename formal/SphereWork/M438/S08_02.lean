import SphereWork.M438.C08

namespace Sphere.Work.M438.S08_02

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C08

def tree : BTree := (.splitR 211840 (.splitX 400000 (.splitQ 140480 .leaf (.splitR 140480 .leaf (.splitX 360000 (.splitQ 176160 .leaf (.splitR 176160 .leaf (.splitX 340000 (.splitQ 194000 (.splitR 194000 .leaf (.splitX 330000 .leaf .leaf)) (.splitR 194000 (.splitX 330000 .leaf .leaf) (.splitX 330000 (.splitQ 202920 .leaf .leaf) (.splitQ 202920 .leaf .leaf)))) (.splitQ 194000 .leaf (.splitR 194000 .leaf (.splitX 350000 .leaf .leaf)))))) (.splitQ 176160 .leaf (.splitR 176160 .leaf (.splitX 380000 .leaf .leaf)))))) .leaf) (.splitX 400000 (.splitQ 140480 .leaf (.splitR 283200 (.splitX 360000 (.splitQ 176160 (.splitR 247520 (.splitX 340000 .leaf .leaf) (.splitX 340000 .leaf .leaf)) (.splitR 247520 (.splitX 340000 (.splitQ 194000 (.splitR 229680 (.splitX 330000 .leaf .leaf) (.splitX 330000 .leaf .leaf)) (.splitR 229680 (.splitX 330000 (.splitQ 202920 .leaf (.splitR 220760 .leaf .leaf)) (.splitQ 202920 .leaf (.splitR 220760 .leaf (.splitX 335000 .leaf .leaf)))) (.splitX 330000 (.splitQ 202920 .leaf .leaf) (.splitQ 202920 .leaf (.splitR 238600 (.splitX 335000 .leaf .leaf) (.splitX 335000 .leaf .leaf)))))) (.splitQ 194000 (.splitR 229680 .leaf .leaf) (.splitR 229680 (.splitX 350000 (.splitQ 202920 .leaf (.splitR 220760 .leaf (.splitX 345000 .leaf .leaf))) .leaf) (.splitX 350000 (.splitQ 202920 .leaf (.splitR 238600 (.splitX 345000 .leaf .leaf) (.splitX 345000 .leaf .leaf))) (.splitQ 202920 .leaf (.splitR 238600 .leaf .leaf)))))) (.splitX 340000 (.splitQ 194000 (.splitR 265360 (.splitX 330000 .leaf .leaf) (.splitX 330000 .leaf .leaf)) (.splitR 265360 (.splitX 330000 .leaf (.splitQ 202920 .leaf (.splitR 256440 .leaf .leaf))) (.splitX 330000 .leaf (.splitQ 202920 .leaf .leaf)))) (.splitQ 194000 (.splitR 265360 (.splitX 350000 .leaf .leaf) (.splitX 350000 .leaf .leaf)) (.splitR 265360 (.splitX 350000 (.splitQ 202920 .leaf (.splitR 256440 (.splitX 345000 .leaf .leaf) (.splitX 345000 .leaf .leaf))) (.splitQ 202920 .leaf (.splitR 256440 (.splitX 355000 .leaf .leaf) (.splitX 355000 .leaf .leaf)))) (.splitX 350000 (.splitQ 202920 .leaf (.splitR 274280 .leaf .leaf)) (.splitQ 202920 .leaf (.splitR 274280 .leaf .leaf)))))))) (.splitQ 176160 .leaf (.splitR 247520 (.splitX 380000 (.splitQ 194000 .leaf (.splitR 229680 .leaf (.splitX 370000 .leaf .leaf))) .leaf) (.splitX 380000 (.splitQ 194000 .leaf (.splitR 265360 (.splitX 370000 .leaf .leaf) (.splitX 370000 .leaf .leaf))) .leaf)))) (.splitX 360000 (.splitQ 176160 (.splitR 318880 (.splitX 340000 .leaf .leaf) (.splitX 340000 .leaf .leaf)) (.splitR 318880 (.splitX 340000 (.splitQ 194000 (.splitR 301040 (.splitX 330000 .leaf .leaf) .leaf) (.splitR 301040 (.splitX 330000 .leaf .leaf) .leaf)) (.splitQ 194000 (.splitR 301040 .leaf .leaf) (.splitR 301040 (.splitX 350000 .leaf (.splitQ 202920 .leaf .leaf)) (.splitX 350000 .leaf .leaf)))) (.splitX 340000 (.splitQ 194000 .leaf .leaf) (.splitQ 194000 .leaf (.splitR 336720 (.splitX 350000 .leaf .leaf) .leaf))))) (.splitQ 176160 .leaf (.splitR 318880 (.splitX 380000 (.splitQ 194000 .leaf (.splitR 301040 (.splitX 370000 .leaf .leaf) (.splitX 370000 .leaf .leaf))) .leaf) (.splitX 380000 (.splitQ 194000 .leaf (.splitR 336720 .leaf .leaf)) .leaf)))))) .leaf))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 69120 211840 69120 354560 320000 480000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (69120 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 211840)
    (hr : (69120 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 354560)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 480000) :
    remSum8 8 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 69120 211840 69120 354560 320000 480000 q r x hq hr hx ok

end Sphere.Work.M438.S08_02
