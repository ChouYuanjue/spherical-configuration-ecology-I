import SphereTasks.Part7
import SphereTasks.Part4

/- The explicit antiprism coordinates and four inner-product classes are adapted from
rofmulc18k, M405 at 8feac8e53d137355a061fae98f366e25417c28cb, under CC BY-NC 4.0. -/

namespace Sphere.Work.M722
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

/-- The four inner products in the order used by `squareEnergy`. -/
private noncomputable def c₁ (h : ℝ) : ℝ := h
private noncomputable def c₂ (h : ℝ) : ℝ := 2 * h - 1
private noncomputable def c₃ (h : ℝ) : ℝ := -h + (1 - h) * (Real.sqrt 2 / 2)
private noncomputable def c₄ (h : ℝ) : ℝ := -h - (1 - h) * (Real.sqrt 2 / 2)

private noncomputable def explicitAntiprism (h : ℝ) : Points 8 :=
  let r := Real.sqrt (1 - h)
  let d := r * (Real.sqrt 2 / 2)
  let z := Real.sqrt h
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

private lemma antiprism_eq_explicit {h : ℝ} (hh0 : 0 ≤ h) :
    antiprism h = explicitAntiprism h := by
  have hs : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hns : (-Real.sqrt h) ^ 2 = h := by rw [neg_sq, hs]
  have hp2 : Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 := by ring
  have hp3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h14 : Real.pi / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  have h24 : (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have h34 : (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = (Real.pi / 4 + Real.pi / 2) + Real.pi := by ring
  funext i
  fin_cases i <;>
    simp only [antiprism, explicitAntiprism, polar]
  · norm_num [hs, hp2]
  · norm_num [hs, hp2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · norm_num [hs]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp
  · norm_num [hs]
    rw [hp3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · norm_num [hns, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · norm_num [hns]
    rw [h14, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h24, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h34, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp

private lemma antiprism_pairs {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) =
      8 * f (c₁ h) + 4 * f (c₂ h) + 8 * f (c₃ h) + 8 * f (c₄ h) := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def]
  norm_num
  simp only [explicitAntiprism, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, inner_xyz]
  ring_nf
  simp only [hh, hr, hs2]
  have e2a : -(1 - h) + h = c₂ h := by unfold c₂; ring
  have e2b : (1 - h) * 2 * (-1 / 2) + h = c₂ h := by unfold c₂; ring
  have e3 : (1 - h) * Real.sqrt 2 * (1 / 2) - h = c₃ h := by unfold c₃; ring
  have e4 : (1 - h) * Real.sqrt 2 * (-1 / 2) - h = c₄ h := by unfold c₄; ring
  rw [e2a, e2b, e3, e4]
  unfold c₁
  ring



set_option maxRecDepth 4096 in
theorem antiprism_upper {h H : ℝ} {n : ℕ} (hn : 64 ≤ n)
    (hl : 0.282 ≤ h) (hu : h ≤ 1/3) (hh : h ≤ H) (hH : 0.298 ≤ H) :
    shiftSum (antiprism h) n < (8.25:ℝ)*(1+H)^n := by
  have h₀ : 0 ≤ h := by linarith
  have h₁ : h ≤ 1 := by linarith
  have hg : 0 < 1+H := by linarith
  have hA (a b : ℝ) (ha : 0 ≤ a) (hle : a ≤ b*(1+H)) :
      a^n ≤ b^n*(1+H)^n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha hle n
  have hs : 0.7 < Real.sqrt 2/2 ∧ Real.sqrt 2/2 < 0.7072 := by
    constructor
    · have ht : (1.4:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · have ht : Real.sqrt 2 < 1.4144 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
  have hbase₁ : (1+h)^n ≤ (1+H)^n := pow_le_pow_left₀ (by linarith) (by linarith) n
  have hbase₂ : (2*h)^n ≤ (1/2:ℝ)^n*(1+H)^n :=
    hA _ _ (by linarith) (by linarith)
  have hbase₃ : ((1+Real.sqrt 2/2)*(1-h))^n ≤ (17/18:ℝ)^n*(1+H)^n := by
    apply hA _ _ (mul_nonneg (by linarith [hs.1]) (by linarith))
    have ht := mul_le_mul_of_nonneg_right (show 1+Real.sqrt 2/2 ≤ (1.7072:ℝ) by linarith [hs.2])
      (show 0 ≤ 1-h by linarith)
    linarith
  have hbase₄ : ((1-Real.sqrt 2/2)*(1-h))^n ≤ (1/2:ℝ)^n*(1+H)^n := by
    apply hA _ _ (mul_nonneg (by linarith [hs.2]) (by linarith))
    have ht := mul_le_mul_of_nonneg_right (show 1-Real.sqrt 2/2 ≤ (0.3:ℝ) by linarith [hs.1])
      (show 0 ≤ 1-h by linarith)
    linarith
  have hformula : shiftSum (antiprism h) n = 8*(1+h)^n+4*(2*h)^n+
      8*((1+Real.sqrt 2/2)*(1-h))^n+8*((1-Real.sqrt 2/2)*(1-h))^n := by
    change Energy (dot (fun t : ℝ => (1+t)^n)) (antiprism h) = _
    rw [antiprism_pairs h₀ h₁]
    unfold c₁ c₂ c₃ c₄
    rw [show (1:ℝ)+(2*h-1) = 2*h by ring,
      show 1+(-h+(1-h)*(Real.sqrt 2/2)) = (1+Real.sqrt 2/2)*(1-h) by ring,
      show 1+(-h-(1-h)*(Real.sqrt 2/2)) = (1-Real.sqrt 2/2)*(1-h) by ring]
  have hc₁ : (1/2:ℝ)^n ≤ (1/2:ℝ)^64 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hc₂ : (17/18:ℝ)^n ≤ (17/18:ℝ)^64 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hc : 8+12*(1/2:ℝ)^n+8*(17/18:ℝ)^n < 8.25 := by
    have hc0 : 8+12*(1/2:ℝ)^64+8*(17/18:ℝ)^64 < 8.25 := by norm_num
    linarith
  calc
    _ ≤ (8+12*(1/2:ℝ)^n+8*(17/18:ℝ)^n)*(1+H)^n := by rw [hformula]; linarith
    _ < _ := mul_lt_mul_of_pos_right hc (pow_pos hg n)

end Sphere.Work.M722
