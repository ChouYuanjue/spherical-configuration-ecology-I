import SphereTasks.Part8D

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM882 : M882 := by
  intro s l h x hs ⟨hl, hh⟩
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  constructor
  · intro hsign
    have bounds : (h : ℝ)⁻¹ ≤ ((s : ℝ) * x)⁻¹ ∧
        ((s : ℝ) * x)⁻¹ ≤ (l : ℝ)⁻¹ := by
      rcases hsign with pos | neg
      · have hp : 0 < (l : ℝ) := by exact_mod_cast pos
        exact ⟨inv_antitoneOn_Ioi (hp.trans_le hl) (hp.trans_le (hl.trans hh)) hh,
          inv_antitoneOn_Ioi hp (hp.trans_le hl) hl⟩
      · have hn : (h : ℝ) < 0 := by exact_mod_cast neg
        exact ⟨inv_antitoneOn_Iio (hh.trans_lt hn) hn hh,
          inv_antitoneOn_Iio ((hl.trans hh).trans_lt hn) (hh.trans_lt hn) hl⟩
    have scale : (s : ℝ)^2 * ((s : ℝ) * x)⁻¹ = s * x⁻¹ := by
      rw [mul_inv_rev]
      field_simp [hs'.ne']
    rw [div_eq_mul_inv, div_eq_mul_inv, ← scale]
    exact ⟨mul_le_mul_of_nonneg_left bounds.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_left bounds.2 (sq_nonneg _)⟩
  · intro a b hl0 ha hb hlo hhi
    have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl0
    have hx := nonneg_of_mul_nonneg_right (hl'.trans hl) hs'
    have hlo' : (a : ℝ)*a ≤ (l : ℝ)*s := by exact_mod_cast hlo
    have hhi' : (h : ℝ)*s ≤ (b : ℝ)*b := by exact_mod_cast hhi
    have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have hsqrt := Real.sq_sqrt hx
    have hsquare : ((s : ℝ) * Real.sqrt x)^2 = s^2*x := by rw [mul_pow, hsqrt]
    constructor
    · apply le_of_sq_le_sq _ (mul_nonneg hs'.le (Real.sqrt_nonneg x))
      nlinarith [mul_le_mul_of_nonneg_right hl hs'.le]
    · apply le_of_sq_le_sq _ hb'
      nlinarith [mul_le_mul_of_nonneg_right hh hs'.le]

end Sphere.Proofs
