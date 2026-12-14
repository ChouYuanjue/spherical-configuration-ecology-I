import SphereWork.M438.C08
import SphereWork.M438.S08_00
import SphereWork.M438.S08_01
import SphereWork.M438.S08_02
import SphereWork.M438.S08_03
import SphereWork.M438.S08_04
import SphereWork.M438.S08_05
import SphereWork.M438.S08_06
import SphereWork.M438.S08_07
import SphereWork.M438.S08_08
import SphereWork.M438.S08_09

namespace Sphere.Work.M438.K08

open Sphere.Tasks Sphere.Work.M438 Sphere.Work.M438.C08

theorem prove (hM407 : M407) :
    ∃ a b s q₀ : ℝ, -1 ≤ a ∧ a < b ∧ b < 1 ∧
      cubicPositive 8 a b ∧ 0 < s ∧ q₀ ∈ Set.Icc 0 1 ∧
      (0 < q₀ → normalizedJ 8 < (3 * (1 - q₀) / 2) ^ 8) ∧
      ∀ q r x, q ∈ Set.Icc q₀ 1 → r ∈ Set.Icc q₀ 1 → 0 ≤ x →
        let R := remPower 8 (3 / 4) a b
        remSum8 8 a b / 4 < (R (1 - 2 * q) + R (1 - 2 * r)) / 2 +
          2 * R (gapBase q r x + Real.sqrt (q * r)) + 2 * R (gapBase q r x - Real.sqrt (q * r)) + s * (x - 1 / 2) := by
  refine ⟨(aQ : ℝ), (bQ : ℝ), (sQ : ℝ), (q0Q : ℝ), ?_, ?_, ?_, cubic_ok, ?_, ⟨?_, ?_⟩, q0_ok, ?_⟩
  · unfold aQ; norm_num
  · unfold aQ bQ; norm_num
  · unfold bQ; norm_num
  · unfold sQ; norm_num
  · unfold q0Q; norm_num
  · unfold q0Q; norm_num
  · intro q r x hq hr hx
    have hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) t :=
      (hM407 8 (3 / 4) (aQ : ℝ) (bQ : ℝ) (by decide) (by norm_num)
        (by unfold aQ; norm_num) (by unfold aQ bQ; norm_num)).1
    by_cases hx1 : 1 < x
    · exact tail_x_gt1 hR_nn (by unfold sQ; norm_num) tail_le hq.2 hr.2
        (le_trans (by unfold q0Q; norm_num) hq.1) (le_trans (by unfold q0Q; norm_num) hr.1) hx1
    · have hxle : x ≤ 1 := not_lt.mp hx1
      have hD : (D_nat : ℝ) = (640000 : ℝ) := by unfold D_nat; norm_num
      have hq_box : (69120 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (640000 : ℝ) := by
        have h1 : (q0Q : ℝ) * D_nat = 69120 := by unfold q0Q D_nat; norm_num
        constructor
        · nlinarith only [hq.1, h1, D_posR]
        · nlinarith only [hq.2, D_posR, hD]
      have hr_box : (69120 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (640000 : ℝ) := by
        have h1 : (q0Q : ℝ) * D_nat = 69120 := by unfold q0Q D_nat; norm_num
        constructor
        · nlinarith only [hr.1, h1, D_posR]
        · nlinarith only [hr.2, D_posR, hD]
      have hx_box : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (640000 : ℝ) :=
        ⟨mul_nonneg D_posR.le hx, by nlinarith only [hxle, D_posR, hD]⟩
      by_cases h_half : (D_nat : ℝ) * x ≤ (320000 : ℝ)
      · have hx_halfL : (0 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (320000 : ℝ) := ⟨hx_box.1, h_half⟩
        by_cases hq_1 : (D_nat : ℝ) * q ≤ (354560 : ℝ)
        · have hqL_1 : (69120 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (354560 : ℝ) := ⟨hq_box.1, hq_1⟩
          exact S08_00.cover hR_nn q r x hqL_1 hr_box hx_halfL
        · have hqR_1 : (354560 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (640000 : ℝ) := ⟨le_of_not_ge hq_1, hq_box.2⟩
          exact S08_01.cover hR_nn q r x hqR_1 hr_box hx_halfL
      · have hx_halfR : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (640000 : ℝ) := ⟨le_of_not_ge h_half, hx_box.2⟩
        by_cases hq_1 : (D_nat : ℝ) * q ≤ (354560 : ℝ)
        · have hqL_1 : (69120 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (354560 : ℝ) := ⟨hq_box.1, hq_1⟩
          by_cases hr_2 : (D_nat : ℝ) * r ≤ (354560 : ℝ)
          · have hrL_2 : (69120 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (354560 : ℝ) := ⟨hr_box.1, hr_2⟩
            by_cases hx_3 : (D_nat : ℝ) * x ≤ (480000 : ℝ)
            · have hxL_3 : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (480000 : ℝ) := ⟨hx_halfR.1, hx_3⟩
              by_cases hq_4 : (D_nat : ℝ) * q ≤ (211840 : ℝ)
              · have hqL_4 : (69120 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (211840 : ℝ) := ⟨hqL_1.1, hq_4⟩
                exact S08_02.cover hR_nn q r x hqL_4 hrL_2 hxL_3
              · have hqR_4 : (211840 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (354560 : ℝ) := ⟨le_of_not_ge hq_4, hqL_1.2⟩
                by_cases hr_5 : (D_nat : ℝ) * r ≤ (211840 : ℝ)
                · have hrL_5 : (69120 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (211840 : ℝ) := ⟨hrL_2.1, hr_5⟩
                  exact S08_03.cover hR_nn q r x hqR_4 hrL_5 hxL_3
                · have hrR_5 : (211840 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (354560 : ℝ) := ⟨le_of_not_ge hr_5, hrL_2.2⟩
                  by_cases hx_6 : (D_nat : ℝ) * x ≤ (400000 : ℝ)
                  · have hxL_6 : (320000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (400000 : ℝ) := ⟨hxL_3.1, hx_6⟩
                    by_cases hq_7 : (D_nat : ℝ) * q ≤ (283200 : ℝ)
                    · have hqL_7 : (211840 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (283200 : ℝ) := ⟨hqR_4.1, hq_7⟩
                      exact S08_04.cover hR_nn q r x hqL_7 hrR_5 hxL_6
                    · have hqR_7 : (283200 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (354560 : ℝ) := ⟨le_of_not_ge hq_7, hqR_4.2⟩
                      exact S08_05.cover hR_nn q r x hqR_7 hrR_5 hxL_6
                  · have hxR_6 : (400000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (480000 : ℝ) := ⟨le_of_not_ge hx_6, hxL_3.2⟩
                    exact S08_06.cover hR_nn q r x hqR_4 hrR_5 hxR_6
            · have hxR_3 : (480000 : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ (640000 : ℝ) := ⟨le_of_not_ge hx_3, hx_halfR.2⟩
              exact S08_07.cover hR_nn q r x hqL_1 hrL_2 hxR_3
          · have hrR_2 : (354560 : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ (640000 : ℝ) := ⟨le_of_not_ge hr_2, hr_box.2⟩
            exact S08_08.cover hR_nn q r x hqL_1 hrR_2 hx_halfR
        · have hqR_1 : (354560 : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ (640000 : ℝ) := ⟨le_of_not_ge hq_1, hq_box.2⟩
          exact S08_09.cover hR_nn q r x hqR_1 hr_box hx_halfR

end Sphere.Work.M438.K08
