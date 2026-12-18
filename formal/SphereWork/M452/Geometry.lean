import SphereTasks.Part4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs
namespace M452Aux

open Sphere.Tasks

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

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.cos_two_pi_sub, cos_two_pi_div_three]

lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring,
    Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

lemma cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_three]

lemma sin_five_pi_div_three : Real.sin (5 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
    Real.sin_two_pi_sub, Real.sin_pi_div_three]
  ring

lemma cos_third (t : ℝ) (h : t = -(2 * Real.pi / 3) ∨ t = 2 * Real.pi / 3 ∨
    t = -(4 * Real.pi / 3) ∨ t = 4 * Real.pi / 3) : Real.cos t = -(1 / 2) := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [Real.cos_neg, cos_two_pi_div_three]
  · exact cos_two_pi_div_three
  · rw [Real.cos_neg, cos_four_pi_div_three]
  · exact cos_four_pi_div_three

lemma cos_sixth (t : ℝ) (h : t = -(Real.pi / 3) ∨ t = Real.pi / 3 ∨
    t = -(5 * Real.pi / 3) ∨ t = 5 * Real.pi / 3) : Real.cos t = 1 / 2 := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [Real.cos_neg, Real.cos_pi_div_three]
  · exact Real.cos_pi_div_three
  · rw [Real.cos_neg, cos_five_pi_div_three]
  · exact cos_five_pi_div_three

lemma cos_half (t : ℝ) (h : t = -Real.pi ∨ t = Real.pi) : Real.cos t = -1 := by
  rcases h with rfl | rfl
  · rw [Real.cos_neg, Real.cos_pi]
  · exact Real.cos_pi

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

lemma turn_polar_pos (a z φ : ℝ) : turn a 1 1 (polar z φ) = polar z (φ + a) := by
  ext k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_add, Real.sin_add] <;> ring

lemma turn_polar_neg (a z φ : ℝ) : turn a (-1) 1 (polar z φ) = polar z (a - φ) := by
  ext k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_sub, Real.sin_sub] <;> ring

lemma turn_xyz_north (a s : ℝ) : turn a s 1 (xyz 0 0 1) = xyz 0 0 1 := by
  ext k
  fin_cases k <;> simp [turn, xyz]

lemma polar_add_two_pi (z φ : ℝ) : polar z (φ + 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma polar_sub_two_pi (z φ : ℝ) : polar z (φ - 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

lemma turn_add_pos (a b : ℝ) (p : E) :
    turn (a + b) 1 1 p = turn a 1 1 (turn b 1 1 p) := by
  ext k
  fin_cases k <;> simp [turn, xyz, Real.cos_add, Real.sin_add] <;> ring

lemma turn_neg_comp (a : ℝ) (p : E) :
    turn a (-1) 1 p = turn a 1 1 (turn 0 (-1) 1 p) := by
  ext k
  fin_cases k <;> simp [turn, xyz]

lemma turn_zero_pos (p : E) : turn 0 1 1 p = p := by
  ext k
  fin_cases k <;> simp [turn, xyz]

lemma turn_norm (a s : ℝ) (hs : Sign s) (p : E) : ‖turn a s 1 p‖ = ‖p‖ := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : ‖turn a s 1 p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hp : p = xyz (p 0) (p 1) (p 2) := by
      ext k; fin_cases k <;> rfl
    conv_rhs => rw [hp]
    dsimp [turn]
    rw [inner_xyz, inner_xyz]
    have hcs := Real.cos_sq_add_sin_sq a
    calc
      (Real.cos a * p 0 - Real.sin a * (s * p 1)) * (Real.cos a * p 0 - Real.sin a * (s * p 1)) +
          (Real.sin a * p 0 + Real.cos a * (s * p 1)) * (Real.sin a * p 0 + Real.cos a * (s * p 1)) +
          1 * p 2 * (1 * p 2) =
          (Real.cos a ^ 2 + Real.sin a ^ 2) * p 0 ^ 2 +
            (Real.cos a ^ 2 + Real.sin a ^ 2) * (s ^ 2 * p 1 ^ 2) + p 2 ^ 2 := by ring
      _ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [hcs, hs2]; ring
  nlinarith [norm_nonneg (turn a s 1 p), norm_nonneg p]

noncomputable def turnLM (a s : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s 1
  map_add' p q := by
    ext k
    fin_cases k <;> simp [turn, xyz] <;> ring
  map_smul' r p := by
    ext k
    fin_cases k <;> simp [turn, xyz] <;> ring

noncomputable def turnO (a s : ℝ) (hs : Sign s) : O :=
  (LinearIsometry.mk (turnLM a s) (turn_norm a s hs)).toLinearIsometryEquiv rfl

@[simp] lemma turnO_apply (a s : ℝ) (hs : Sign s) (p : E) :
    (turnO a s hs : E → E) p = turn a s 1 p := rfl

end M452Aux
end Sphere.Proofs
