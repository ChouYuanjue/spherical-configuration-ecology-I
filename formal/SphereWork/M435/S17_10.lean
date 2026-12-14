import SphereWork.M435.C17

namespace Sphere.Work.M435.S17_10

open Sphere Sphere.Tasks Sphere.Work.M435 C17

def tree : BTree := (.splitR 805306368 (.splitX 1476395008 (.splitQ 134217728 (.splitX 1409286144 (.pass0 134217728 536870912) (.pass0 134217728 536870912)) (.splitR 671088640 (.splitX 1409286144 (.pass1 201326592 603979776 149949 113512) (.splitQ 201326592 (.pass0 201326592 536870912) (.pass1 234881024 603979776 101255 105091))) (.splitX 1409286144 (.pass0 268435456 671088640) (.pass0 268435456 671088640)))) (.splitQ 134217728 (.pass0 134217728 536870912) (.splitR 671088640 (.splitR 603979776 (.pass0 268435456 536870912) (.pass0 268435456 603979776)) (.pass0 268435456 671088640)))) (.pass0 268435456 805306368))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 0 268435456 536870912 1073741824 1342177280 1610612736 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 268435456)
    (hr : (536870912 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 1073741824)
    (hx : (1342177280 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 1610612736)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 0 268435456 536870912 1073741824 1342177280 1610612736 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S17_10
