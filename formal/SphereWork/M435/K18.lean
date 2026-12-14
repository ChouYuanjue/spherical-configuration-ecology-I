import SphereWork.M435.C18
import SphereWork.M435.S18_00
import SphereWork.M435.S18_01
import SphereWork.M435.S18_02
import SphereWork.M435.S18_03
import SphereWork.M435.S18_04
import SphereWork.M435.S18_05
import SphereWork.M435.S18_06
import SphereWork.M435.S18_07
import SphereWork.M435.S18_08
import SphereWork.M435.S18_09
import SphereWork.M435.S18_10
import SphereWork.M435.S18_11
import SphereWork.M435.S18_12
import SphereWork.M435.S18_13
import SphereWork.M435.S18_14
import SphereWork.M435.S18_15
import SphereWork.M435.S18_16
import SphereWork.M435.S18_17
import SphereWork.M435.S18_18
import SphereWork.M435.S18_19
import SphereWork.M435.S18_20
import SphereWork.M435.S18_21
import SphereWork.M435.S18_22

namespace Sphere.Work.M435.K18

open Sphere Sphere.Tasks Sphere.Work.M435 C18

theorem cover_sym (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hqr : q ≤ r) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) := by
  have hq : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ D_nat :=
    ⟨mul_nonneg D_posR.le hq0, mul_le_of_le_one_right D_posR.le hq1⟩
  have hr : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ D_nat :=
    ⟨mul_nonneg D_posR.le hr0, mul_le_of_le_one_right D_posR.le hr1⟩
  have hx : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ D_nat :=
    ⟨mul_nonneg D_posR.le hx0, mul_le_of_le_one_right D_posR.le hx1⟩
  by_cases hm1 : (D_nat : ℝ) * x ≤ 2147483648
  ·
    by_cases hm2 : (D_nat : ℝ) * q ≤ 2147483648
    ·
      by_cases hm3 : (D_nat : ℝ) * r ≤ 2147483648
      ·
        by_cases hm4 : (D_nat : ℝ) * x ≤ 1073741824
        ·
          exact S18_00.cover hR_nn (And.intro hq.1 hm2) (And.intro hr.1 hm3) (And.intro (And.intro hx.1 hm1).1 hm4) hqr
        ·
          by_cases hm5 : (D_nat : ℝ) * q ≤ 1073741824
          ·
            by_cases hm6 : (D_nat : ℝ) * r ≤ 1073741824
            ·
              by_cases hm7 : (D_nat : ℝ) * x ≤ 1610612736
              ·
                by_cases hm8 : (D_nat : ℝ) * q ≤ 536870912
                ·
                  by_cases hm9 : (D_nat : ℝ) * r ≤ 536870912
                  ·
                    by_cases hm10 : (D_nat : ℝ) * x ≤ 1342177280
                    ·
                      exact S18_01.cover hR_nn (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8) (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9) (And.intro (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).1 hm10) hqr
                    ·
                      by_cases hm11 : (D_nat : ℝ) * q ≤ 268435456
                      ·
                        exact S18_02.cover hR_nn (And.intro (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).1 hm11) (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9) (And.intro (le_of_lt (not_le.mp hm10)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2) hqr
                      ·
                        by_cases hm12 : (D_nat : ℝ) * r ≤ 268435456
                        ·
                          exact S18_03.cover hR_nn (And.intro (le_of_lt (not_le.mp hm11)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2) (And.intro (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9).1 hm12) (And.intro (le_of_lt (not_le.mp hm10)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2) hqr
                        ·
                          by_cases hm13 : (D_nat : ℝ) * x ≤ 1476395008
                          ·
                            by_cases hm14 : (D_nat : ℝ) * q ≤ 402653184
                            ·
                              exact S18_04.cover hR_nn (And.intro (And.intro (le_of_lt (not_le.mp hm11)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2).1 hm14) (And.intro (le_of_lt (not_le.mp hm12)) (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9).2) (And.intro (And.intro (le_of_lt (not_le.mp hm10)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).1 hm13) hqr
                            ·
                              by_cases hm15 : (D_nat : ℝ) * r ≤ 402653184
                              ·
                                exact S18_05.cover hR_nn (And.intro (le_of_lt (not_le.mp hm14)) (And.intro (le_of_lt (not_le.mp hm11)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2).2) (And.intro (And.intro (le_of_lt (not_le.mp hm12)) (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9).2).1 hm15) (And.intro (And.intro (le_of_lt (not_le.mp hm10)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).1 hm13) hqr
                              ·
                                by_cases hm16 : (D_nat : ℝ) * x ≤ 1409286144
                                ·
                                  exact S18_06.cover hR_nn (And.intro (le_of_lt (not_le.mp hm14)) (And.intro (le_of_lt (not_le.mp hm11)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2).2) (And.intro (le_of_lt (not_le.mp hm15)) (And.intro (le_of_lt (not_le.mp hm12)) (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9).2).2) (And.intro (And.intro (And.intro (le_of_lt (not_le.mp hm10)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).1 hm13).1 hm16) hqr
                                ·
                                  by_cases hm17 : (D_nat : ℝ) * q ≤ 469762048
                                  ·
                                    exact S18_07.cover hR_nn (And.intro (And.intro (le_of_lt (not_le.mp hm14)) (And.intro (le_of_lt (not_le.mp hm11)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2).2).1 hm17) (And.intro (le_of_lt (not_le.mp hm15)) (And.intro (le_of_lt (not_le.mp hm12)) (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9).2).2) (And.intro (le_of_lt (not_le.mp hm16)) (And.intro (And.intro (le_of_lt (not_le.mp hm10)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).1 hm13).2) hqr
                                  ·
                                    exact S18_08.cover hR_nn (And.intro (le_of_lt (not_le.mp hm17)) (And.intro (le_of_lt (not_le.mp hm14)) (And.intro (le_of_lt (not_le.mp hm11)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2).2).2) (And.intro (le_of_lt (not_le.mp hm15)) (And.intro (le_of_lt (not_le.mp hm12)) (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9).2).2) (And.intro (le_of_lt (not_le.mp hm16)) (And.intro (And.intro (le_of_lt (not_le.mp hm10)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).1 hm13).2) hqr
                          ·
                            exact S18_09.cover hR_nn (And.intro (le_of_lt (not_le.mp hm11)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2) (And.intro (le_of_lt (not_le.mp hm12)) (And.intro (And.intro (And.intro hr.1 hm3).1 hm6).1 hm9).2) (And.intro (le_of_lt (not_le.mp hm13)) (And.intro (le_of_lt (not_le.mp hm10)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).2) hqr
                  ·
                    by_cases hm18 : (D_nat : ℝ) * x ≤ 1342177280
                    ·
                      exact S18_10.cover hR_nn (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8) (And.intro (le_of_lt (not_le.mp hm9)) (And.intro (And.intro hr.1 hm3).1 hm6).2) (And.intro (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).1 hm18) hqr
                    ·
                      by_cases hm19 : (D_nat : ℝ) * q ≤ 268435456
                      ·
                        exact S18_11.cover hR_nn (And.intro (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).1 hm19) (And.intro (le_of_lt (not_le.mp hm9)) (And.intro (And.intro hr.1 hm3).1 hm6).2) (And.intro (le_of_lt (not_le.mp hm18)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2) hqr
                      ·
                        by_cases hm20 : (D_nat : ℝ) * r ≤ 805306368
                        ·
                          by_cases hm21 : (D_nat : ℝ) * x ≤ 1476395008
                          ·
                            by_cases hm22 : (D_nat : ℝ) * q ≤ 402653184
                            ·
                              exact S18_12.cover hR_nn (And.intro (And.intro (le_of_lt (not_le.mp hm19)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2).1 hm22) (And.intro (And.intro (le_of_lt (not_le.mp hm9)) (And.intro (And.intro hr.1 hm3).1 hm6).2).1 hm20) (And.intro (And.intro (le_of_lt (not_le.mp hm18)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).1 hm21) hqr
                            ·
                              exact S18_13.cover hR_nn (And.intro (le_of_lt (not_le.mp hm22)) (And.intro (le_of_lt (not_le.mp hm19)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2).2) (And.intro (And.intro (le_of_lt (not_le.mp hm9)) (And.intro (And.intro hr.1 hm3).1 hm6).2).1 hm20) (And.intro (And.intro (le_of_lt (not_le.mp hm18)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).1 hm21) hqr
                          ·
                            exact S18_14.cover hR_nn (And.intro (le_of_lt (not_le.mp hm19)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2) (And.intro (And.intro (le_of_lt (not_le.mp hm9)) (And.intro (And.intro hr.1 hm3).1 hm6).2).1 hm20) (And.intro (le_of_lt (not_le.mp hm21)) (And.intro (le_of_lt (not_le.mp hm18)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2).2) hqr
                        ·
                          exact S18_15.cover hR_nn (And.intro (le_of_lt (not_le.mp hm19)) (And.intro (And.intro (And.intro hq.1 hm2).1 hm5).1 hm8).2) (And.intro (le_of_lt (not_le.mp hm20)) (And.intro (le_of_lt (not_le.mp hm9)) (And.intro (And.intro hr.1 hm3).1 hm6).2).2) (And.intro (le_of_lt (not_le.mp hm18)) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7).2) hqr
                ·
                  exact S18_16.cover hR_nn (And.intro (le_of_lt (not_le.mp hm8)) (And.intro (And.intro hq.1 hm2).1 hm5).2) (And.intro (And.intro hr.1 hm3).1 hm6) (And.intro (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).1 hm7) hqr
              ·
                exact S18_17.cover hR_nn (And.intro (And.intro hq.1 hm2).1 hm5) (And.intro (And.intro hr.1 hm3).1 hm6) (And.intro (le_of_lt (not_le.mp hm7)) (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2).2) hqr
            ·
              exact S18_18.cover hR_nn (And.intro (And.intro hq.1 hm2).1 hm5) (And.intro (le_of_lt (not_le.mp hm6)) (And.intro hr.1 hm3).2) (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2) hqr
          ·
            exact S18_19.cover hR_nn (And.intro (le_of_lt (not_le.mp hm5)) (And.intro hq.1 hm2).2) (And.intro hr.1 hm3) (And.intro (le_of_lt (not_le.mp hm4)) (And.intro hx.1 hm1).2) hqr
      ·
        exact S18_20.cover hR_nn (And.intro hq.1 hm2) (And.intro (le_of_lt (not_le.mp hm3)) hr.2) (And.intro hx.1 hm1) hqr
    ·
      exact S18_21.cover hR_nn (And.intro (le_of_lt (not_le.mp hm2)) hq.2) hr (And.intro hx.1 hm1) hqr
  ·
    exact S18_22.cover hR_nn hq hr (And.intro (le_of_lt (not_le.mp hm1)) hx.2) hqr

theorem prove (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ Rfn t)
    {q r x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x) :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 <
      (Rfn (Real.sqrt q) + Rfn (-Real.sqrt q) + (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r))) / 2 +
        Rfn (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + antiSlope jVal / 1000 * (x - 1 / 3) := by
  by_cases hx1 : x ≤ 1
  · rcases le_total q r with hqr | hrq
    · exact cover_sym hR_nn hq0 hq1 hr0 hr1 hx0 hx1 hqr
    · have h := cover_sym hR_nn hr0 hr1 hq0 hq1 hx0 hx1 hrq
      have hgap : gapBase r q x - Real.sqrt (r * q) = gapBase q r x - Real.sqrt (q * r) := by
        unfold gapBase; rw [mul_comm (1 - r) (1 - q), mul_comm r q]
      rw [add_comm (Rfn (Real.sqrt r) + Rfn (-Real.sqrt r)), hgap] at h
      exact h
  · exact tail_x_gt1 hR_nn hs_pos htail_le hq1 hr1 (lt_of_not_ge hx1)

end Sphere.Work.M435.K18
