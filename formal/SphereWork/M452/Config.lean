import SphereTasks.Part4
namespace Sphere.Proofs.M452Rect
open Sphere.Tasks Sphere
open scoped RealInnerProductSpace BigOperators
noncomputable section

lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

lemma polar_inner (s t a c : ℝ) :
    ⟪polar s a, polar t c⟫ =
      Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) * Real.cos (a - c) + s * t := by
  unfold polar
  rw [inner_xyz, Real.cos_sub]
  ring

lemma polar_norm {z a : ℝ} (hz : z ^ 2 ≤ 1) : ‖polar z a‖ = 1 := by
  have hsq : ‖polar z a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, polar_inner, sub_self, Real.cos_zero, mul_one,
      ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)]
    ring
  nlinarith [norm_nonneg (polar z a)]

lemma xyz_north_norm : ‖xyz 0 0 1‖ = 1 := by
  have hsq : ‖xyz 0 0 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]
    norm_num
  nlinarith [norm_nonneg (xyz 0 0 1)]

@[simp] lemma cos_pi_third : Real.cos (Real.pi * (1/3)) = 1/2 := by
  rw [show Real.pi * (1/3 : ℝ) = Real.pi/3 by ring, Real.cos_pi_div_three]
@[simp] lemma sin_pi_third : Real.sin (Real.pi * (1/3)) = Real.sqrt 3/2 := by
  rw [show Real.pi * (1/3 : ℝ) = Real.pi/3 by ring, Real.sin_pi_div_three]
@[simp] lemma cos_pi_two_third : Real.cos (Real.pi * (2/3)) = -1/2 := by
  rw [show Real.pi * (2/3 : ℝ) = Real.pi - Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
@[simp] lemma sin_pi_two_third : Real.sin (Real.pi * (2/3)) = Real.sqrt 3/2 := by
  rw [show Real.pi * (2/3 : ℝ) = Real.pi - Real.pi/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
@[simp] lemma cos_pi_four_third : Real.cos (Real.pi * (4/3)) = -1/2 := by
  rw [show Real.pi * (4/3 : ℝ) = Real.pi + Real.pi/3 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
@[simp] lemma sin_pi_four_third : Real.sin (Real.pi * (4/3)) = -Real.sqrt 3/2 := by
  rw [show Real.pi * (4/3 : ℝ) = Real.pi + Real.pi/3 by ring, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
@[simp] lemma cos_pi_five_third : Real.cos (Real.pi * (5/3)) = 1/2 := by
  rw [show Real.pi * (5/3 : ℝ) = 2*Real.pi - Real.pi/3 by ring, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
@[simp] lemma sin_pi_five_third : Real.sin (Real.pi * (5/3)) = -Real.sqrt 3/2 := by
  rw [show Real.pi * (5/3 : ℝ) = 2*Real.pi - Real.pi/3 by ring, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

@[simp] lemma cos_form1 : Real.cos (Real.pi / 3) = 1/2 := Real.cos_pi_div_three
@[simp] lemma sin_form1 : Real.sin (Real.pi / 3) = Real.sqrt 3/2 := Real.sin_pi_div_three
@[simp] lemma cos_form1b : Real.cos (Real.pi * 3⁻¹) = 1/2 := by
  rw [show Real.pi * 3⁻¹ = Real.pi / 3 by ring, Real.cos_pi_div_three]
@[simp] lemma sin_form1b : Real.sin (Real.pi * 3⁻¹) = Real.sqrt 3/2 := by
  rw [show Real.pi * 3⁻¹ = Real.pi / 3 by ring, Real.sin_pi_div_three]
@[simp] lemma cos_form2 : Real.cos (2 * Real.pi / 3) = -1/2 := by
  rw [show 2 * Real.pi / 3 = Real.pi * (2/3) by ring, cos_pi_two_third]
@[simp] lemma sin_form2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3/2 := by
  rw [show 2 * Real.pi / 3 = Real.pi * (2/3) by ring, sin_pi_two_third]
@[simp] lemma cos_form2b : Real.cos (Real.pi * 2 / 3) = -1/2 := by
  rw [show Real.pi * 2 / 3 = Real.pi * (2/3) by ring, cos_pi_two_third]
@[simp] lemma sin_form2b : Real.sin (Real.pi * 2 / 3) = Real.sqrt 3/2 := by
  rw [show Real.pi * 2 / 3 = Real.pi * (2/3) by ring, sin_pi_two_third]
@[simp] lemma cos_form4 : Real.cos (4 * Real.pi / 3) = -1/2 := by
  rw [show 4 * Real.pi / 3 = Real.pi * (4/3) by ring, cos_pi_four_third]
@[simp] lemma sin_form4 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3/2 := by
  rw [show 4 * Real.pi / 3 = Real.pi * (4/3) by ring, sin_pi_four_third]
@[simp] lemma cos_form4b : Real.cos (Real.pi * 4 / 3) = -1/2 := by
  rw [show Real.pi * 4 / 3 = Real.pi * (4/3) by ring, cos_pi_four_third]
@[simp] lemma sin_form4b : Real.sin (Real.pi * 4 / 3) = -Real.sqrt 3/2 := by
  rw [show Real.pi * 4 / 3 = Real.pi * (4/3) by ring, sin_pi_four_third]
@[simp] lemma cos_form5 : Real.cos (5 * Real.pi / 3) = 1/2 := by
  rw [show 5 * Real.pi / 3 = Real.pi * (5/3) by ring, cos_pi_five_third]
@[simp] lemma sin_form5 : Real.sin (5 * Real.pi / 3) = -Real.sqrt 3/2 := by
  rw [show 5 * Real.pi / 3 = Real.pi * (5/3) by ring, sin_pi_five_third]
@[simp] lemma cos_form5b : Real.cos (Real.pi * 5 / 3) = 1/2 := by
  rw [show Real.pi * 5 / 3 = Real.pi * (5/3) by ring, cos_pi_five_third]
@[simp] lemma sin_form5b : Real.sin (Real.pi * 5 / 3) = -Real.sqrt 3/2 := by
  rw [show Real.pi * 5 / 3 = Real.pi * (5/3) by ring, sin_pi_five_third]

@[simp] lemma cos_neg1 : Real.cos (Real.pi * (-1/3)) = 1/2 := by
  rw [show Real.pi * (-1/3 : ℝ) = -(Real.pi * (1/3)) by ring, Real.cos_neg, cos_pi_third]
@[simp] lemma sin_neg1 : Real.sin (Real.pi * (-1/3)) = -Real.sqrt 3/2 := by
  rw [show Real.pi * (-1/3 : ℝ) = -(Real.pi * (1/3)) by ring, Real.sin_neg, sin_pi_third]; ring
@[simp] lemma cos_neg2 : Real.cos (Real.pi * (-2/3)) = -1/2 := by
  rw [show Real.pi * (-2/3 : ℝ) = -(Real.pi * (2/3)) by ring, Real.cos_neg, cos_pi_two_third]
@[simp] lemma sin_neg2 : Real.sin (Real.pi * (-2/3)) = -Real.sqrt 3/2 := by
  rw [show Real.pi * (-2/3 : ℝ) = -(Real.pi * (2/3)) by ring, Real.sin_neg, sin_pi_two_third]; ring
@[simp] lemma cos_neg4 : Real.cos (Real.pi * (-4/3)) = -1/2 := by
  rw [show Real.pi * (-4/3 : ℝ) = -(Real.pi * (4/3)) by ring, Real.cos_neg, cos_pi_four_third]
@[simp] lemma sin_neg4 : Real.sin (Real.pi * (-4/3)) = Real.sqrt 3/2 := by
  rw [show Real.pi * (-4/3 : ℝ) = -(Real.pi * (4/3)) by ring, Real.sin_neg, sin_pi_four_third]; ring
@[simp] lemma cos_neg5 : Real.cos (Real.pi * (-5/3)) = 1/2 := by
  rw [show Real.pi * (-5/3 : ℝ) = -(Real.pi * (5/3)) by ring, Real.cos_neg, cos_pi_five_third]
@[simp] lemma sin_neg5 : Real.sin (Real.pi * (-5/3)) = Real.sqrt 3/2 := by
  rw [show Real.pi * (-5/3 : ℝ) = -(Real.pi * (5/3)) by ring, Real.sin_neg, sin_pi_five_third]; ring

lemma polar_eq_polar_iff_of_pos {z1 z2 α β : ℝ} (hz : 0 < 1 - z1^2) :
    polar z1 α = polar z2 β ↔ z1 = z2 ∧ Real.cos α = Real.cos β ∧ Real.sin α = Real.sin β := by
  constructor
  · intro h
    have h2 : (polar z1 α) 2 = (polar z2 β) 2 := congrArg (fun x : E => x 2) h
    simp [polar, xyz] at h2
    subst h2
    have hcos : Real.sqrt (1 - z1^2) * Real.cos α = Real.sqrt (1 - z1^2) * Real.cos β := by
      have h0 : (polar z1 α) 0 = (polar z1 β) 0 := congrArg (fun x : E => x 0) h
      simpa [polar, xyz] using h0
    have hsin : Real.sqrt (1 - z1^2) * Real.sin α = Real.sqrt (1 - z1^2) * Real.sin β := by
      have h1 : (polar z1 α) 1 = (polar z1 β) 1 := congrArg (fun x : E => x 1) h
      simpa [polar, xyz] using h1
    exact ⟨rfl, mul_left_cancel₀ (Real.sqrt_pos.mpr hz).ne' hcos,
      mul_left_cancel₀ (Real.sqrt_pos.mpr hz).ne' hsin⟩
  · rintro ⟨hz2, hc, hs⟩
    subst hz2
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [polar, xyz, hc, hs]

lemma triangles7_norm {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (i : Fin 7) :
    ‖triangles7 a b (Real.pi/3) i‖ = 1 := by
  have ha2 : a^2 ≤ 1 := by have := abs_le.mp ha; nlinarith
  have hb2 : b^2 ≤ 1 := by have := abs_le.mp hb; nlinarith
  fin_cases i <;> simp [triangles7]
  all_goals first | exact xyz_north_norm | (exact polar_norm (by nlinarith [ha2])) | (exact polar_norm (by nlinarith [hb2]))

set_option maxHeartbeats 800000 in
lemma triangles7_injective {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    Function.Injective (triangles7 a b (Real.pi/3)) := by
  have ha' : 0 < 1 - a^2 := by have := abs_lt.mp ha; nlinarith
  have hb' : 0 < 1 - b^2 := by have := abs_lt.mp hb; nlinarith
  have hAa := abs_lt.mp ha
  have hBb := abs_lt.mp hb
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [triangles7] at h ⊢
  all_goals first
  | rfl
  | (exfalso
     have h2 := congrArg (fun x : E => x 2) h
     simp [polar, xyz] at h2
     linarith)
  | (exfalso
     have htr := (polar_eq_polar_iff_of_pos (z1 := a) (z2 := b) ha').mp h
     obtain ⟨hz, hc, hs⟩ := htr
     ring_nf at hc hs; simp at hc hs
     try norm_num at hc hs
     try nlinarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)])
  | (exfalso
     have htr := (polar_eq_polar_iff_of_pos (z1 := b) (z2 := a) hb').mp h
     obtain ⟨hz, hc, hs⟩ := htr
     ring_nf at hc hs; simp at hc hs
     try norm_num at hc hs
     try nlinarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)])
  | (exfalso
     have htr := (polar_eq_polar_iff_of_pos (z1 := a) (z2 := a) ha').mp h
     obtain ⟨hz, hc, hs⟩ := htr
     ring_nf at hc hs; simp at hc hs
     try norm_num at hc hs
     try nlinarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)])
  | (exfalso
     have htr := (polar_eq_polar_iff_of_pos (z1 := b) (z2 := b) hb').mp h
     obtain ⟨hz, hc, hs⟩ := htr
     ring_nf at hc hs; simp at hc hs
     try norm_num at hc hs
     try nlinarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)])

lemma triangles7_configuration {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    Configuration (triangles7 a b (Real.pi/3)) :=
  ⟨triangles7_injective ha hb, triangles7_norm ha.le hb.le⟩

/-- The six inner products of `triangles7 a b (π/3)` and the ring energy formula. -/
lemma triangles7_energy (f : ℝ → ℝ) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    Energy (dot f) (triangles7 a b (Real.pi / 3)) = ringEnergy f a b := by
  have ha2 : 0 ≤ 1 - a ^ 2 := by have := abs_le.mp ha; nlinarith
  have hb2 : 0 ≤ 1 - b ^ 2 := by have := abs_le.mp hb; nlinarith
  unfold Energy dot ringEnergy
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  norm_num
  simp only [triangles7, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
  norm_num
  simp only [polar_inner]
  simp only [polar]
  simp only [inner_xyz]
  ring_nf
  simp only [Real.sq_sqrt ha2, Real.sq_sqrt hb2]
  simp
  ring_nf

end
end Sphere.Proofs.M452Rect
