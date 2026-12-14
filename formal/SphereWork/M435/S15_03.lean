import SphereWork.M435.C15

namespace Sphere.Work.M435.S15_03

open Sphere Sphere.Tasks Sphere.Work.M435 C15

def tree : BTree := (.splitX 1476395008 (.pass1 402653184 268435456 102718 53510) (.splitX 1543503872 (.pass1 402653184 134217728 90685 37837) (.pass0 335544320 268435456)))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 268435456 536870912 0 268435456 1342177280 1610612736 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (268435456 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 536870912)
    (hr : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 268435456)
    (hx : (1342177280 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 1610612736)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 268435456 536870912 0 268435456 1342177280 1610612736 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S15_03
