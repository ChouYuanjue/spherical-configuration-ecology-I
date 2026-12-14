import SphereWork.M438.C08

namespace Sphere.Work.M438.S08_03

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C08

def tree : BTree := (.splitX 400000 (.splitQ 283200 (.splitR 140480 .leaf (.splitX 360000 (.splitQ 247520 (.splitR 176160 (.splitX 340000 .leaf .leaf) (.splitX 340000 (.splitQ 229680 (.splitR 194000 (.splitX 330000 .leaf .leaf) (.splitX 330000 (.splitQ 220760 (.splitR 202920 .leaf .leaf) (.splitR 202920 .leaf .leaf)) (.splitQ 220760 (.splitR 202920 .leaf .leaf) (.splitR 202920 .leaf (.splitX 335000 .leaf .leaf))))) (.splitR 194000 (.splitX 330000 .leaf .leaf) (.splitX 330000 (.splitQ 238600 (.splitR 202920 .leaf .leaf) .leaf) (.splitQ 238600 (.splitR 202920 .leaf (.splitX 335000 .leaf .leaf)) (.splitR 202920 .leaf (.splitX 335000 .leaf .leaf)))))) (.splitQ 229680 (.splitR 194000 .leaf (.splitX 350000 (.splitQ 220760 .leaf (.splitR 202920 .leaf (.splitX 345000 .leaf .leaf))) .leaf)) (.splitR 194000 .leaf (.splitX 350000 (.splitQ 238600 (.splitR 202920 .leaf (.splitX 345000 .leaf .leaf)) (.splitR 202920 .leaf (.splitX 345000 .leaf .leaf))) (.splitQ 238600 .leaf (.splitR 202920 .leaf .leaf))))))) (.splitR 176160 (.splitX 340000 .leaf .leaf) (.splitX 340000 (.splitQ 265360 (.splitR 194000 (.splitX 330000 .leaf .leaf) (.splitX 330000 .leaf (.splitQ 256440 (.splitR 202920 .leaf .leaf) (.splitR 202920 .leaf .leaf)))) (.splitR 194000 (.splitX 330000 .leaf .leaf) (.splitX 330000 .leaf (.splitQ 274280 .leaf .leaf)))) (.splitQ 265360 (.splitR 194000 (.splitX 350000 .leaf .leaf) (.splitX 350000 (.splitQ 256440 (.splitR 202920 .leaf (.splitX 345000 .leaf .leaf)) (.splitR 202920 .leaf (.splitX 345000 .leaf .leaf))) (.splitQ 256440 (.splitR 202920 .leaf (.splitX 355000 .leaf .leaf)) (.splitR 202920 .leaf (.splitX 355000 .leaf .leaf))))) (.splitR 194000 (.splitX 350000 .leaf .leaf) (.splitX 350000 (.splitQ 274280 (.splitR 202920 .leaf .leaf) (.splitR 202920 .leaf .leaf)) (.splitQ 274280 (.splitR 202920 .leaf .leaf) (.splitR 202920 .leaf .leaf)))))))) (.splitQ 247520 (.splitR 176160 .leaf (.splitX 380000 (.splitQ 229680 .leaf (.splitR 194000 .leaf (.splitX 370000 .leaf .leaf))) .leaf)) (.splitR 176160 .leaf (.splitX 380000 (.splitQ 265360 (.splitR 194000 .leaf (.splitX 370000 .leaf .leaf)) (.splitR 194000 .leaf (.splitX 370000 .leaf .leaf))) .leaf))))) (.splitR 140480 .leaf (.splitX 360000 (.splitQ 318880 (.splitR 176160 (.splitX 340000 .leaf .leaf) (.splitX 340000 (.splitQ 301040 (.splitR 194000 (.splitX 330000 .leaf .leaf) (.splitX 330000 .leaf .leaf)) (.splitR 194000 .leaf .leaf)) (.splitQ 301040 (.splitR 194000 .leaf (.splitX 350000 .leaf (.splitQ 292120 .leaf .leaf))) (.splitR 194000 .leaf (.splitX 350000 .leaf .leaf))))) (.splitR 176160 (.splitX 340000 .leaf .leaf) (.splitX 340000 (.splitQ 336720 (.splitR 194000 .leaf .leaf) .leaf) (.splitQ 336720 (.splitR 194000 .leaf (.splitX 350000 .leaf .leaf)) (.splitR 194000 .leaf .leaf))))) (.splitQ 318880 (.splitR 176160 .leaf (.splitX 380000 (.splitQ 301040 (.splitR 194000 .leaf (.splitX 370000 .leaf .leaf)) (.splitR 194000 .leaf (.splitX 370000 .leaf .leaf))) .leaf)) (.splitR 176160 .leaf (.splitX 380000 (.splitQ 336720 (.splitR 194000 .leaf .leaf) .leaf) .leaf)))))) .leaf)

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 211840 354560 69120 211840 320000 480000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (211840 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 354560)
    (hr : (69120 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 211840)
    (hx : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 480000) :
    remSum8 8 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 211840 354560 69120 211840 320000 480000 q r x hq hr hx ok

end Sphere.Work.M438.S08_03
