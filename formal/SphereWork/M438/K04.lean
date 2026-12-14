import SphereWork.M438.C04
import SphereWork.M438.S04_00
import SphereWork.M438.S04_01
import SphereWork.M438.S04_02
import SphereWork.M438.S04_03
import SphereWork.M438.S04_04
import SphereWork.M438.S04_05
import SphereWork.M438.S04_06
import SphereWork.M438.S04_07
import SphereWork.M438.S04_08
import SphereWork.M438.S04_09
import SphereWork.M438.S04_10
import SphereWork.M438.S04_11
import SphereWork.M438.S04_12
import SphereWork.M438.S04_13
import SphereWork.M438.S04_14
import SphereWork.M438.S04_15
import SphereWork.M438.S04_16
import SphereWork.M438.S04_17
import SphereWork.M438.S04_18
import SphereWork.M438.S04_19
import SphereWork.M438.S04_20
import SphereWork.M438.S04_21

namespace Sphere.Work.M438.K04

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C04

theorem prove (hM407 : M407) :
    ∃ a b s q₀ : ℝ, -1 ≤ a ∧ a < b ∧ b < 1 ∧
      cubicPositive 4 a b ∧ 0 < s ∧ q₀ ∈ Set.Icc 0 1 ∧
      (0 < q₀ → normalizedJ 4 < (3 * (1 - q₀) / 2) ^ 4) ∧
      ∀ q r x, q ∈ Set.Icc q₀ 1 → r ∈ Set.Icc q₀ 1 → 0 ≤ x →
        let R := remPower 4 (3 / 4) a b
        remSum8 4 a b / 4 < (R (1 - 2 * q) + R (1 - 2 * r)) / 2 +
          2 * R (gapBase q r x + Real.sqrt (q * r)) + 2 * R (gapBase q r x - Real.sqrt (q * r)) + s * (x - 1 / 2) := by
  refine ⟨(aQ : ℝ), (bQ : ℝ), (sQ : ℝ), (q0Q : ℝ), ?_, ?_, ?_, cubic_ok, ?_, ⟨?_, ?_⟩, q0_ok, ?_⟩
  · unfold aQ; norm_num
  · unfold aQ bQ; norm_num
  · unfold bQ; norm_num
  · unfold sQ; norm_num
  · unfold q0Q; norm_num
  · unfold q0Q; norm_num
  · intro q r x hq hr hx
    have hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) t :=
      (hM407 4 (3 / 4) (aQ : ℝ) (bQ : ℝ) (by decide) (by norm_num)
        (by unfold aQ; norm_num) (by unfold aQ bQ; norm_num)).1
    by_cases hx1 : 1 < x
    · exact tail_x_gt1 hR_nn (by unfold sQ; norm_num) tail_le hq.2 hr.2
        (le_trans (by unfold q0Q; norm_num) hq.1) (le_trans (by unfold q0Q; norm_num) hr.1) hx1
    · have hxle : x ≤ 1 := not_lt.mp hx1
      have hD : (D_nat : ℝ) = (640000 : ℝ) := by unfold D_nat; norm_num
      have hq_box : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (640000 : ℝ) := by
        have h1 : (q0Q : ℝ) * D_nat = 0 := by unfold q0Q D_nat; norm_num
        constructor
        · nlinarith only [hq.1, h1, D_posR]
        · nlinarith only [hq.2, D_posR, hD]
      have hr_box : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (640000 : ℝ) := by
        have h1 : (q0Q : ℝ) * D_nat = 0 := by unfold q0Q D_nat; norm_num
        constructor
        · nlinarith only [hr.1, h1, D_posR]
        · nlinarith only [hr.2, D_posR, hD]
      have hx_box : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (640000 : ℝ) :=
        ⟨mul_nonneg D_posR.le hx, by nlinarith only [hxle, D_posR, hD]⟩
      by_cases h_half : (D_nat : ℝ) * x ≤ (320000 : ℝ)
      · have hx_halfL : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (320000 : ℝ) := ⟨hx_box.1, h_half⟩
        by_cases hq_1 : (D_nat : ℝ) * q ≤ (320000 : ℝ)
        · have hqL_1 : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (320000 : ℝ) := ⟨hq_box.1, hq_1⟩
          by_cases hr_2 : (D_nat : ℝ) * r ≤ (320000 : ℝ)
          · have hrL_2 : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (320000 : ℝ) := ⟨hr_box.1, hr_2⟩
            exact S04_00.cover hR_nn q r x hqL_1 hrL_2 hx_halfL
          · have hrR_2 : (320000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (640000 : ℝ) := ⟨le_of_not_ge hr_2, hr_box.2⟩
            by_cases hq_3 : (D_nat : ℝ) * q ≤ (160000 : ℝ)
            · have hqL_3 : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (160000 : ℝ) := ⟨hqL_1.1, hq_3⟩
              by_cases hr_4 : (D_nat : ℝ) * r ≤ (480000 : ℝ)
              · have hrL_4 : (320000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (480000 : ℝ) := ⟨hrR_2.1, hr_4⟩
                exact S04_01.cover hR_nn q r x hqL_3 hrL_4 hx_halfL
              · have hrR_4 : (480000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (640000 : ℝ) := ⟨le_of_not_ge hr_4, hrR_2.2⟩
                by_cases hx_5 : (D_nat : ℝ) * x ≤ (160000 : ℝ)
                · have hxL_5 : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (160000 : ℝ) := ⟨hx_halfL.1, hx_5⟩
                  by_cases hq_6 : (D_nat : ℝ) * q ≤ (80000 : ℝ)
                  · have hqL_6 : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (80000 : ℝ) := ⟨hqL_3.1, hq_6⟩
                    exact S04_02.cover hR_nn q r x hqL_6 hrR_4 hxL_5
                  · have hqR_6 : (80000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (160000 : ℝ) := ⟨le_of_not_ge hq_6, hqL_3.2⟩
                    by_cases hr_7 : (D_nat : ℝ) * r ≤ (560000 : ℝ)
                    · have hrL_7 : (480000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (560000 : ℝ) := ⟨hrR_4.1, hr_7⟩
                      exact S04_03.cover hR_nn q r x hqR_6 hrL_7 hxL_5
                    · have hrR_7 : (560000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (640000 : ℝ) := ⟨le_of_not_ge hr_7, hrR_4.2⟩
                      by_cases hx_8 : (D_nat : ℝ) * x ≤ (80000 : ℝ)
                      · have hxL_8 : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (80000 : ℝ) := ⟨hxL_5.1, hx_8⟩
                        by_cases hq_9 : (D_nat : ℝ) * q ≤ (120000 : ℝ)
                        · have hqL_9 : (80000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (120000 : ℝ) := ⟨hqR_6.1, hq_9⟩
                          exact S04_04.cover hR_nn q r x hqL_9 hrR_7 hxL_8
                        · have hqR_9 : (120000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (160000 : ℝ) := ⟨le_of_not_ge hq_9, hqR_6.2⟩
                          exact S04_05.cover hR_nn q r x hqR_9 hrR_7 hxL_8
                      · have hxR_8 : (80000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (160000 : ℝ) := ⟨le_of_not_ge hx_8, hxL_5.2⟩
                        exact S04_06.cover hR_nn q r x hqR_6 hrR_7 hxR_8
                · have hxR_5 : (160000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (320000 : ℝ) := ⟨le_of_not_ge hx_5, hx_halfL.2⟩
                  exact S04_07.cover hR_nn q r x hqL_3 hrR_4 hxR_5
            · have hqR_3 : (160000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (320000 : ℝ) := ⟨le_of_not_ge hq_3, hqL_1.2⟩
              exact S04_08.cover hR_nn q r x hqR_3 hrR_2 hx_halfL
        · have hqR_1 : (320000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (640000 : ℝ) := ⟨le_of_not_ge hq_1, hq_box.2⟩
          by_cases hr_10 : (D_nat : ℝ) * r ≤ (320000 : ℝ)
          · have hrL_10 : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (320000 : ℝ) := ⟨hr_box.1, hr_10⟩
            by_cases hq_11 : (D_nat : ℝ) * q ≤ (480000 : ℝ)
            · have hqL_11 : (320000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (480000 : ℝ) := ⟨hqR_1.1, hq_11⟩
              exact S04_09.cover hR_nn q r x hqL_11 hrL_10 hx_halfL
            · have hqR_11 : (480000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (640000 : ℝ) := ⟨le_of_not_ge hq_11, hqR_1.2⟩
              exact S04_10.cover hR_nn q r x hqR_11 hrL_10 hx_halfL
          · have hrR_10 : (320000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (640000 : ℝ) := ⟨le_of_not_ge hr_10, hr_box.2⟩
            exact S04_11.cover hR_nn q r x hqR_1 hrR_10 hx_halfL
      · have hx_halfR : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (640000 : ℝ) := ⟨le_of_not_ge h_half, hx_box.2⟩
        by_cases hq_1 : (D_nat : ℝ) * q ≤ (320000 : ℝ)
        · have hqL_1 : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (320000 : ℝ) := ⟨hq_box.1, hq_1⟩
          by_cases hr_2 : (D_nat : ℝ) * r ≤ (320000 : ℝ)
          · have hrL_2 : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (320000 : ℝ) := ⟨hr_box.1, hr_2⟩
            by_cases hq_3 : (D_nat : ℝ) * q ≤ (160000 : ℝ)
            · have hqL_3 : (0 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (160000 : ℝ) := ⟨hqL_1.1, hq_3⟩
              exact S04_12.cover hR_nn q r x hqL_3 hrL_2 hx_halfR
            · have hqR_3 : (160000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (320000 : ℝ) := ⟨le_of_not_ge hq_3, hqL_1.2⟩
              by_cases hr_4 : (D_nat : ℝ) * r ≤ (160000 : ℝ)
              · have hrL_4 : (0 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (160000 : ℝ) := ⟨hrL_2.1, hr_4⟩
                exact S04_13.cover hR_nn q r x hqR_3 hrL_4 hx_halfR
              · have hrR_4 : (160000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (320000 : ℝ) := ⟨le_of_not_ge hr_4, hrL_2.2⟩
                by_cases hx_5 : (D_nat : ℝ) * x ≤ (480000 : ℝ)
                · have hxL_5 : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (480000 : ℝ) := ⟨hx_halfR.1, hx_5⟩
                  by_cases hq_6 : (D_nat : ℝ) * q ≤ (240000 : ℝ)
                  · have hqL_6 : (160000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (240000 : ℝ) := ⟨hqR_3.1, hq_6⟩
                    exact S04_14.cover hR_nn q r x hqL_6 hrR_4 hxL_5
                  · have hqR_6 : (240000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (320000 : ℝ) := ⟨le_of_not_ge hq_6, hqR_3.2⟩
                    by_cases hr_7 : (D_nat : ℝ) * r ≤ (240000 : ℝ)
                    · have hrL_7 : (160000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (240000 : ℝ) := ⟨hrR_4.1, hr_7⟩
                      exact S04_15.cover hR_nn q r x hqR_6 hrL_7 hxL_5
                    · have hrR_7 : (240000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (320000 : ℝ) := ⟨le_of_not_ge hr_7, hrR_4.2⟩
                      by_cases hx_8 : (D_nat : ℝ) * x ≤ (400000 : ℝ)
                      · have hxL_8 : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (400000 : ℝ) := ⟨hxL_5.1, hx_8⟩
                        exact S04_16.cover hR_nn q r x hqR_6 hrR_7 hxL_8
                      · have hxR_8 : (400000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (480000 : ℝ) := ⟨le_of_not_ge hx_8, hxL_5.2⟩
                        by_cases hq_9 : (D_nat : ℝ) * q ≤ (280000 : ℝ)
                        · have hqL_9 : (240000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (280000 : ℝ) := ⟨hqR_6.1, hq_9⟩
                          exact S04_17.cover hR_nn q r x hqL_9 hrR_7 hxR_8
                        · have hqR_9 : (280000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (320000 : ℝ) := ⟨le_of_not_ge hq_9, hqR_6.2⟩
                          exact S04_18.cover hR_nn q r x hqR_9 hrR_7 hxR_8
                · have hxR_5 : (480000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (640000 : ℝ) := ⟨le_of_not_ge hx_5, hx_halfR.2⟩
                  exact S04_19.cover hR_nn q r x hqR_3 hrR_4 hxR_5
          · have hrR_2 : (320000 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (640000 : ℝ) := ⟨le_of_not_ge hr_2, hr_box.2⟩
            exact S04_20.cover hR_nn q r x hqL_1 hrR_2 hx_halfR
        · have hqR_1 : (320000 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (640000 : ℝ) := ⟨le_of_not_ge hq_1, hq_box.2⟩
          exact S04_21.cover hR_nn q r x hqR_1 hr_box hx_halfR

end Sphere.Work.M438.K04
