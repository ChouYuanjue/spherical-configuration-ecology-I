import SphereWork.M435.C17

namespace Sphere.Work.M435.S17_13

open Sphere Sphere.Tasks Sphere.Work.M435 C17

def tree : BTree := (.splitQ 402653184 (.splitR 671088640 (.splitX 1543503872 (.splitR 603979776 (.pass1 335544320 570425344 42091 85448) (.pass0 318767104 603979776)) (.pass0 318767104 536870912)) (.pass0 318767104 671088640)) (.splitR 671088640 (.splitX 1543503872 (.splitQ 469762048 (.splitR 603979776 (.pass0 402653184 536870912) (.pass0 402653184 603979776)) (.pass0 469762048 536870912)) (.pass0 402653184 536870912)) (.pass0 402653184 671088640)))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 268435456 536870912 536870912 805306368 1476395008 1610612736 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (268435456 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 536870912)
    (hr : (536870912 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 805306368)
    (hx : (1476395008 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 1610612736)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 268435456 536870912 536870912 805306368 1476395008 1610612736 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S17_13
