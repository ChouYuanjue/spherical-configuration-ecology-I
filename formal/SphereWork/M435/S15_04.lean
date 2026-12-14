import SphereWork.M435.C15

namespace Sphere.Work.M435.S15_04

open Sphere Sphere.Tasks Sphere.Work.M435 C15

def tree : BTree := (.splitR 402653184 (.splitX 1409286144 (.pass0 335544320 335544320) (.splitX 1442840576 (.pass0 335544320 335544320) (.pass1 335544320 335544320 101129 65536))) (.splitX 1409286144 (.splitQ 335544320 (.splitR 469762048 (.pass0 335544320 402653184) (.pass1 301989888 503316480 140411 84607)) (.splitR 469762048 (.splitX 1375731712 (.pass0 335544320 402653184) (.pass1 369098752 436207616 127893 71245)) (.splitX 1375731712 (.pass0 335544320 469762048) (.pass1 369098752 503316480 116273 76530)))) (.splitQ 335544320 (.splitR 469762048 (.splitX 1442840576 (.pass0 335544320 402653184) (.pass1 301989888 436207616 100848 78764)) (.splitX 1442840576 (.pass1 301989888 503316480 110526 84607) (.pass1 301989888 503316480 90240 84607))) (.splitR 469762048 (.splitX 1442840576 (.pass1 369098752 436207616 107889 71245) (.splitQ 369098752 (.pass1 352321536 436207616 90827 72922) (.splitR 436207616 (.pass1 385875968 419430400 87353 68326) (.splitR 452984832 (.pass1 385875968 444596224 82959 70346) (.pass1 385875968 461373440 80073 71661))))) (.splitX 1442840576 (.splitQ 369098752 (.pass1 352321536 503316480 99876 78331) (.splitR 503316480 (.pass1 385875968 486539264 95919 73589) (.splitQ 385875968 (.pass1 377487360 520093696 91939 76925) (.pass1 394264576 520093696 88548 75271)))) (.splitQ 369098752 (.splitR 503316480 (.pass1 352321536 486539264 82452 77014) (.pass1 352321536 520093696 77010 79625)) (.splitR 503316480 (.splitR 486539264 (.pass1 385875968 478150656 77218 72952) (.pass1 385875968 494927872 74394 74221)) (.splitR 520093696 (.pass1 385875968 511705088 71598 75469) (.pass1 385875968 528482304 68829 76696)))))))))

theorem ok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr tree 268435456 402653184 268435456 536870912 1342177280 1476395008 = true := by
  decide +kernel

theorem cover (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ}
    (hq : (268435456 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ 402653184)
    (hr : (268435456 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ 536870912)
    (hx : (1342177280 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ 1476395008)
    (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) :=
  tree_covers hR_nn hR_eq hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel
    hA hB hh hB_cs hdB_cs hRb_cs hdRb_cs hs hlhs_le tree 268435456 402653184 268435456 536870912 1342177280 1476395008 q r x
    hq hr hx hqr ok

end Sphere.Work.M435.S15_04
