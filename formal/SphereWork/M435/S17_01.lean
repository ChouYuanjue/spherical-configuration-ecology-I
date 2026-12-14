import SphereWork.M435.C17

namespace Sphere.Work.M435.S17_01

open Sphere Sphere.Tasks Sphere.Work.M435 C17

def tree : BTree := (.splitQ 268435456 (.splitX 1207959552 (.pass0 268435456 318767104) (.pass0 268435456 318767104)) (.splitR 268435456 (.pass1 402653184 134217728 216459 37837) (.splitX 1207959552 (.pass0 318767104 318767104) (.splitQ 402653184 (.splitR 402653184 (.pass0 318767104 318767104) (.splitX 1275068416 (.pass0 318767104 402653184) (.pass1 335544320 469762048 158306 77543))) (.splitR 402653184 (.pass1 469762048 335544320 158306 55388) (.splitX 1275068416 (.splitQ 469762048 (.pass0 402653184 402653184) (.pass0 469762048 402653184)) (.splitQ 469762048 (.splitR 469762048 (.pass0 402653184 402653184) (.splitX 1308622848 (.pass0 402653184 469762048) (.pass1 436207616 503316480 141285 70397))) (.splitR 469762048 (.pass1 503316480 436207616 150695 61011) (.splitX 1308622848 (.pass1 503316480 503316480 146761 65536) (.splitQ 503316480 (.pass1 486539264 503316480 131409 66656) (.pass1 520093696 503316480 124995 64470)))))))))))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 0 536870912 0 536870912 1073741824 1342177280 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 536870912)
    (hr : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 536870912)
    (hx : (1073741824 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 1342177280)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 0 536870912 0 536870912 1073741824 1342177280 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S17_01
