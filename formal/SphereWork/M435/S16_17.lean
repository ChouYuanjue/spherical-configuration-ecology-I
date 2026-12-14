import SphereWork.M435.C16

namespace Sphere.Work.M435.S16_17

open Sphere Sphere.Tasks Sphere.Work.M435 C16

def tree : BTree := (.splitX 1610612736 (.splitQ 536870912 (.splitR 1610612736 (.pass0 318767104 1073741824) (.pass0 318767104 1610612736)) (.splitR 1610612736 (.splitQ 805306368 (.pass0 536870912 1073741824) (.pass0 805306368 1073741824)) (.pass0 536870912 1610612736))) (.splitR 1610612736 (.pass0 318767104 1073741824) (.pass0 318767104 1610612736)))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 0 1073741824 1073741824 2147483648 1073741824 2147483648 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 1073741824)
    (hr : (1073741824 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 2147483648)
    (hx : (1073741824 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 2147483648)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 0 1073741824 1073741824 2147483648 1073741824 2147483648 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S16_17
