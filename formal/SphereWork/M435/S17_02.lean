import SphereWork.M435.C17

namespace Sphere.Work.M435.S17_02

open Sphere Sphere.Tasks Sphere.Work.M435 C17

def tree : BTree := (.splitR 268435456 (.splitX 1476395008 (.pass0 268435456 268435456) (.splitX 1543503872 (.pass0 268435456 268435456) (.pass0 268435456 268435456))) (.splitX 1476395008 (.splitQ 134217728 (.pass0 134217728 318767104) (.splitR 402653184 (.splitX 1409286144 (.pass0 268435456 318767104) (.pass0 268435456 318767104)) (.splitX 1409286144 (.pass0 268435456 402653184) (.splitR 469762048 (.pass1 201326592 436207616 133294 96466) (.pass1 201326592 503316480 123750 103622))))) (.splitQ 134217728 (.splitX 1543503872 (.pass0 134217728 318767104) (.pass0 134217728 318767104)) (.splitR 402653184 (.splitX 1543503872 (.pass1 201326592 335544320 105840 84607) (.pass0 268435456 318767104)) (.splitX 1543503872 (.splitR 469762048 (.pass1 201326592 436207616 91291 96466) (.pass1 201326592 503316480 82114 103622)) (.pass0 268435456 402653184))))))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 0 268435456 0 536870912 1342177280 1610612736 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 268435456)
    (hr : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 536870912)
    (hx : (1342177280 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 1610612736)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 0 268435456 0 536870912 1342177280 1610612736 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S17_02
