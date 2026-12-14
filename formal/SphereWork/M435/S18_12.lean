import SphereWork.M435.C18

namespace Sphere.Work.M435.S18_12

open Sphere Sphere.Tasks Sphere.Work.M435 C18

def tree : BTree := (.splitR 671088640 (.splitX 1409286144 (.splitQ 335544320 (.splitR 603979776 (.splitR 570425344 (.pass1 301989888 553648128 132381 88736) (.pass1 301989888 587202560 127131 91386)) (.pass1 301989888 637534208 119393 95222)) (.splitR 603979776 (.splitX 1375731712 (.pass1 369098752 570425344 124442 81472) (.splitR 570425344 (.pass1 369098752 553648128 107846 80265) (.pass1 369098752 587202560 102345 82661))) (.splitX 1375731712 (.pass1 369098752 637534208 113429 86131) (.splitQ 369098752 (.pass1 352321536 637534208 98005 88158) (.pass1 385875968 637534208 90546 84238))))) (.splitQ 335544320 (.splitR 603979776 (.splitR 570425344 (.pass1 301989888 553648128 92655 88736) (.pass1 301989888 587202560 87584 91386)) (.pass1 301989888 637534208 80115 95222)) (.splitR 603979776 (.splitX 1442840576 (.splitQ 369098752 (.splitR 570425344 (.pass1 352321536 553648128 91692 82154) (.pass1 352321536 587202560 86351 84607)) (.splitR 570425344 (.splitR 553648128 (.pass1 385875968 545259520 86046 77904) (.pass1 385875968 562036736 83282 79093)) (.pass1 385875968 587202560 79179 80844))) (.splitQ 369098752 (.splitR 570425344 (.pass1 352321536 553648128 71669 82154) (.pass0 335544320 570425344)) (.splitR 570425344 (.splitQ 385875968 (.pass1 377487360 553648128 66439 79368) (.pass1 394264576 553648128 63020 77661)) (.pass1 385875968 587202560 59330 80844)))) (.splitX 1442840576 (.pass1 369098752 637534208 74771 86131) (.pass0 335544320 603979776))))) (.splitX 1409286144 (.splitR 738197504 (.pass1 335544320 704643072 101121 94971) (.pass0 318767104 738197504)) (.pass0 318767104 671088640)))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 268435456 402653184 536870912 805306368 1342177280 1476395008 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (268435456 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 402653184)
    (hr : (536870912 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 805306368)
    (hx : (1342177280 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 1476395008)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 268435456 402653184 536870912 805306368 1342177280 1476395008 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S18_12
