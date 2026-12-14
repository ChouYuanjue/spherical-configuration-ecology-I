import SphereWork.M435.C16

namespace Sphere.Work.M435.S16_05

open Sphere Sphere.Tasks Sphere.Work.M435 C16

def tree : BTree := (.splitX 1409286144 (.pass1 469762048 335544320 118906 55388) (.splitX 1442840576 (.pass1 469762048 335544320 98759 55388) (.pass1 469762048 335544320 88579 55388)))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 402653184 536870912 268435456 402653184 1342177280 1476395008 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (402653184 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 536870912)
    (hr : (268435456 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 402653184)
    (hx : (1342177280 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 1476395008)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 402653184 536870912 268435456 402653184 1342177280 1476395008 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S16_05
