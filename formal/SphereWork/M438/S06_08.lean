import SphereWork.M438.C06

namespace Sphere.Work.M438.S06_08

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C06

def tree : BTree := (.splitQ 241360 (.splitR 241360 (.splitX 440000 (.splitQ 201496 .leaf (.splitR 201496 .leaf (.splitX 420000 (.splitQ 221428 .leaf .leaf) .leaf))) .leaf) (.splitX 440000 (.splitQ 201496 (.splitR 281224 .leaf .leaf) (.splitR 281224 (.splitX 420000 (.splitQ 221428 .leaf (.splitR 261292 (.splitX 410000 .leaf .leaf) (.splitX 410000 .leaf .leaf))) .leaf) (.splitX 420000 (.splitQ 221428 (.splitR 301156 .leaf .leaf) (.splitR 301156 (.splitX 410000 .leaf .leaf) (.splitX 410000 .leaf .leaf))) .leaf))) .leaf)) (.splitR 241360 (.splitX 440000 (.splitQ 281224 (.splitR 201496 .leaf (.splitX 420000 (.splitQ 261292 (.splitR 221428 .leaf (.splitX 410000 .leaf .leaf)) (.splitR 221428 .leaf (.splitX 410000 .leaf .leaf))) .leaf)) (.splitR 201496 .leaf (.splitX 420000 (.splitQ 301156 (.splitR 221428 .leaf (.splitX 410000 .leaf .leaf)) (.splitR 221428 .leaf (.splitX 410000 .leaf .leaf))) .leaf))) .leaf) (.splitX 440000 (.splitQ 281224 (.splitR 281224 (.splitX 420000 (.splitQ 261292 (.splitR 261292 (.splitX 410000 .leaf .leaf) (.splitX 410000 (.splitQ 251326 .leaf .leaf) .leaf)) (.splitR 261292 (.splitX 410000 (.splitQ 271258 .leaf .leaf) .leaf) (.splitX 410000 (.splitQ 271258 (.splitR 271258 .leaf .leaf) (.splitR 271258 .leaf .leaf)) .leaf))) (.splitQ 261292 .leaf .leaf)) (.splitX 420000 (.splitQ 261292 (.splitR 301156 (.splitX 410000 (.splitQ 251326 .leaf .leaf) .leaf) (.splitX 410000 .leaf .leaf)) (.splitR 301156 (.splitX 410000 (.splitQ 271258 .leaf .leaf) .leaf) (.splitX 410000 (.splitQ 271258 .leaf .leaf) .leaf))) (.splitQ 261292 .leaf (.splitR 301156 .leaf .leaf)))) (.splitR 281224 (.splitX 420000 (.splitQ 301156 (.splitR 261292 (.splitX 410000 (.splitQ 291190 .leaf .leaf) .leaf) (.splitX 410000 (.splitQ 291190 .leaf .leaf) .leaf)) (.splitR 261292 (.splitX 410000 .leaf .leaf) (.splitX 410000 (.splitQ 311122 .leaf .leaf) .leaf))) (.splitQ 301156 .leaf .leaf)) (.splitX 420000 (.splitQ 301156 (.splitR 301156 (.splitX 410000 (.splitQ 291190 .leaf .leaf) .leaf) (.splitX 410000 .leaf .leaf)) (.splitR 301156 (.splitX 410000 .leaf .leaf) (.splitX 410000 .leaf .leaf))) (.splitQ 301156 .leaf .leaf)))) .leaf)))

theorem ok : treeCheck A_iv B_iv h_iv s_iv thr true tree 161632 321088 161632 321088 400000 480000 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) t)
    (q r x : ℝ)
    (hq : (161632 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 321088)
    (hr : (161632 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 321088)
    (hx : (400000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 480000) :
    remSum8 6 (aQ : ℝ) (bQ : ℝ) / 4 <
      (remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * q) +
       remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (1 - 2 * r)) / 2 +
      2 * remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x + Real.sqrt (q * r)) +
      2 * remPower 6 (3 / 4) (aQ : ℝ) (bQ : ℝ) (gapBase q r x - Real.sqrt (q * r)) +
      (sQ : ℝ) * (x - 1 / 2) :=
  tree_covers hR_nn hR_eq hA hB hh hs thr_le tree 161632 321088 161632 321088 400000 480000 q r x hq hr hx ok

end Sphere.Work.M438.S06_08
