-- Adapted from formal/SphereWork/M547/TrigTableC.lean at 51f875e1d5f9121d7e5706634e5beea0a985829f.
-- ChouYuanjue, repository CC BY-NC 4.0. Moved to the independent M546 namespace.
import Mathlib
namespace Sphere.Work.M546.Reused
noncomputable section
open Real

private lemma cos_add_pi_half (θ : ℝ) : Real.cos (θ + Real.pi / 2) = -Real.sin θ := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma cos_sub_pi_half (θ : ℝ) : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
  rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma cos_add_pi (θ : ℝ) : Real.cos (θ + Real.pi) = -Real.cos θ := by
  rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma cos_sub_pi (θ : ℝ) : Real.cos (θ - Real.pi) = -Real.cos θ := by
  rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma cos_3pi_half : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma sin_3pi_half : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma cos_add_3pi_half (θ : ℝ) : Real.cos (θ + 3 * Real.pi / 2) = Real.sin θ := by
  rw [Real.cos_add, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma cos_sub_3pi_half (θ : ℝ) : Real.cos (θ - 3 * Real.pi / 2) = -Real.sin θ := by
  rw [Real.cos_sub, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_0_1 (θ : ℝ) : Real.cos ((0) - (θ)) = Real.cos θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_0_2 (θ : ℝ) : Real.cos ((0) - (Real.pi / 2)) = 0 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_0_3 (θ : ℝ) : Real.cos ((0) - (θ + Real.pi / 2)) = -Real.sin θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_0_4 (θ : ℝ) : Real.cos ((0) - (Real.pi)) = -1 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_0_5 (θ : ℝ) : Real.cos ((0) - (θ + Real.pi)) = -Real.cos θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_0_6 (θ : ℝ) : Real.cos ((0) - (3 * Real.pi / 2)) = 0 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_0_7 (θ : ℝ) : Real.cos ((0) - (θ + 3 * Real.pi / 2)) = Real.sin θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_1_2 (θ : ℝ) : Real.cos ((θ) - (Real.pi / 2)) = Real.sin θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_1_3 (θ : ℝ) : Real.cos ((θ) - (θ + Real.pi / 2)) = 0 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_1_4 (θ : ℝ) : Real.cos ((θ) - (Real.pi)) = -Real.cos θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_1_5 (θ : ℝ) : Real.cos ((θ) - (θ + Real.pi)) = -1 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_1_6 (θ : ℝ) : Real.cos ((θ) - (3 * Real.pi / 2)) = -Real.sin θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_1_7 (θ : ℝ) : Real.cos ((θ) - (θ + 3 * Real.pi / 2)) = 0 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_2_3 (θ : ℝ) : Real.cos ((Real.pi / 2) - (θ + Real.pi / 2)) = Real.cos θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_2_4 (θ : ℝ) : Real.cos ((Real.pi / 2) - (Real.pi)) = 0 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_2_5 (θ : ℝ) : Real.cos ((Real.pi / 2) - (θ + Real.pi)) = -Real.sin θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_2_6 (θ : ℝ) : Real.cos ((Real.pi / 2) - (3 * Real.pi / 2)) = -1 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_2_7 (θ : ℝ) : Real.cos ((Real.pi / 2) - (θ + 3 * Real.pi / 2)) = -Real.cos θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_3_4 (θ : ℝ) : Real.cos ((θ + Real.pi / 2) - (Real.pi)) = Real.sin θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_3_5 (θ : ℝ) : Real.cos ((θ + Real.pi / 2) - (θ + Real.pi)) = 0 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_3_6 (θ : ℝ) : Real.cos ((θ + Real.pi / 2) - (3 * Real.pi / 2)) = -Real.cos θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_3_7 (θ : ℝ) : Real.cos ((θ + Real.pi / 2) - (θ + 3 * Real.pi / 2)) = -1 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_4_5 (θ : ℝ) : Real.cos ((Real.pi) - (θ + Real.pi)) = Real.cos θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_4_6 (θ : ℝ) : Real.cos ((Real.pi) - (3 * Real.pi / 2)) = 0 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_4_7 (θ : ℝ) : Real.cos ((Real.pi) - (θ + 3 * Real.pi / 2)) = -Real.sin θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_5_6 (θ : ℝ) : Real.cos ((θ + Real.pi) - (3 * Real.pi / 2)) = Real.sin θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_5_7 (θ : ℝ) : Real.cos ((θ + Real.pi) - (θ + 3 * Real.pi / 2)) = 0 := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]
private lemma trig_6_7 (θ : ℝ) : Real.cos ((3 * Real.pi / 2) - (θ + 3 * Real.pi / 2)) = Real.cos θ := by simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, cos_3pi_half, sin_3pi_half]; ring_nf; try nlinarith [Real.cos_sq_add_sin_sq θ]

lemma trigP_0_1 (ψ : ℝ) : Real.cos ((0) - (Real.pi / 4 + ψ)) = Real.cos (Real.pi / 4 + ψ) := by
  have h := trig_0_1 (Real.pi / 4 + ψ)
  have harg : ((0) - (Real.pi / 4 + ψ)) = ((0) - ((Real.pi / 4 + ψ))) := by ring
  rw [harg]
  simpa using h
lemma trigP_0_2 (ψ : ℝ) : Real.cos ((0) - (Real.pi / 2)) = 0 := by
  have h := trig_0_2 (Real.pi / 4 + ψ)
  have harg : ((0) - (Real.pi / 2)) = ((0) - (Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_0_3 (ψ : ℝ) : Real.cos ((0) - (Real.pi / 4 + ψ + Real.pi / 2)) = -Real.sin (Real.pi / 4 + ψ) := by
  have h := trig_0_3 (Real.pi / 4 + ψ)
  have harg : ((0) - (Real.pi / 4 + ψ + Real.pi / 2)) = ((0) - ((Real.pi / 4 + ψ) + Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_0_4 (ψ : ℝ) : Real.cos ((0) - (Real.pi)) = -1 := by
  have h := trig_0_4 (Real.pi / 4 + ψ)
  have harg : ((0) - (Real.pi)) = ((0) - (Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_0_5 (ψ : ℝ) : Real.cos ((0) - (Real.pi / 4 + ψ + Real.pi)) = -Real.cos (Real.pi / 4 + ψ) := by
  have h := trig_0_5 (Real.pi / 4 + ψ)
  have harg : ((0) - (Real.pi / 4 + ψ + Real.pi)) = ((0) - ((Real.pi / 4 + ψ) + Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_0_6 (ψ : ℝ) : Real.cos ((0) - (3 * Real.pi / 2)) = 0 := by
  have h := trig_0_6 (Real.pi / 4 + ψ)
  have harg : ((0) - (3 * Real.pi / 2)) = ((0) - (3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_0_7 (ψ : ℝ) : Real.cos ((0) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = Real.sin (Real.pi / 4 + ψ) := by
  have h := trig_0_7 (Real.pi / 4 + ψ)
  have harg : ((0) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = ((0) - ((Real.pi / 4 + ψ) + 3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_1_2 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ) - (Real.pi / 2)) = Real.sin (Real.pi / 4 + ψ) := by
  have h := trig_1_2 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ) - (Real.pi / 2)) = (((Real.pi / 4 + ψ)) - (Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_1_3 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ) - (Real.pi / 4 + ψ + Real.pi / 2)) = 0 := by
  have h := trig_1_3 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ) - (Real.pi / 4 + ψ + Real.pi / 2)) = (((Real.pi / 4 + ψ)) - ((Real.pi / 4 + ψ) + Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_1_4 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ) - (Real.pi)) = -Real.cos (Real.pi / 4 + ψ) := by
  have h := trig_1_4 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ) - (Real.pi)) = (((Real.pi / 4 + ψ)) - (Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_1_5 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ) - (Real.pi / 4 + ψ + Real.pi)) = -1 := by
  have h := trig_1_5 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ) - (Real.pi / 4 + ψ + Real.pi)) = (((Real.pi / 4 + ψ)) - ((Real.pi / 4 + ψ) + Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_1_6 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ) - (3 * Real.pi / 2)) = -Real.sin (Real.pi / 4 + ψ) := by
  have h := trig_1_6 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ) - (3 * Real.pi / 2)) = (((Real.pi / 4 + ψ)) - (3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_1_7 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = 0 := by
  have h := trig_1_7 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = (((Real.pi / 4 + ψ)) - ((Real.pi / 4 + ψ) + 3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_2_3 (ψ : ℝ) : Real.cos ((Real.pi / 2) - (Real.pi / 4 + ψ + Real.pi / 2)) = Real.cos (Real.pi / 4 + ψ) := by
  have h := trig_2_3 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 2) - (Real.pi / 4 + ψ + Real.pi / 2)) = ((Real.pi / 2) - ((Real.pi / 4 + ψ) + Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_2_4 (ψ : ℝ) : Real.cos ((Real.pi / 2) - (Real.pi)) = 0 := by
  have h := trig_2_4 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 2) - (Real.pi)) = ((Real.pi / 2) - (Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_2_5 (ψ : ℝ) : Real.cos ((Real.pi / 2) - (Real.pi / 4 + ψ + Real.pi)) = -Real.sin (Real.pi / 4 + ψ) := by
  have h := trig_2_5 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 2) - (Real.pi / 4 + ψ + Real.pi)) = ((Real.pi / 2) - ((Real.pi / 4 + ψ) + Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_2_6 (ψ : ℝ) : Real.cos ((Real.pi / 2) - (3 * Real.pi / 2)) = -1 := by
  have h := trig_2_6 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 2) - (3 * Real.pi / 2)) = ((Real.pi / 2) - (3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_2_7 (ψ : ℝ) : Real.cos ((Real.pi / 2) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = -Real.cos (Real.pi / 4 + ψ) := by
  have h := trig_2_7 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 2) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = ((Real.pi / 2) - ((Real.pi / 4 + ψ) + 3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_3_4 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ + Real.pi / 2) - (Real.pi)) = Real.sin (Real.pi / 4 + ψ) := by
  have h := trig_3_4 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ + Real.pi / 2) - (Real.pi)) = (((Real.pi / 4 + ψ) + Real.pi / 2) - (Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_3_5 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ + Real.pi / 2) - (Real.pi / 4 + ψ + Real.pi)) = 0 := by
  have h := trig_3_5 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ + Real.pi / 2) - (Real.pi / 4 + ψ + Real.pi)) = (((Real.pi / 4 + ψ) + Real.pi / 2) - ((Real.pi / 4 + ψ) + Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_3_6 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ + Real.pi / 2) - (3 * Real.pi / 2)) = -Real.cos (Real.pi / 4 + ψ) := by
  have h := trig_3_6 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ + Real.pi / 2) - (3 * Real.pi / 2)) = (((Real.pi / 4 + ψ) + Real.pi / 2) - (3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_3_7 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ + Real.pi / 2) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = -1 := by
  have h := trig_3_7 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ + Real.pi / 2) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = (((Real.pi / 4 + ψ) + Real.pi / 2) - ((Real.pi / 4 + ψ) + 3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_4_5 (ψ : ℝ) : Real.cos ((Real.pi) - (Real.pi / 4 + ψ + Real.pi)) = Real.cos (Real.pi / 4 + ψ) := by
  have h := trig_4_5 (Real.pi / 4 + ψ)
  have harg : ((Real.pi) - (Real.pi / 4 + ψ + Real.pi)) = ((Real.pi) - ((Real.pi / 4 + ψ) + Real.pi)) := by ring
  rw [harg]
  simpa using h
lemma trigP_4_6 (ψ : ℝ) : Real.cos ((Real.pi) - (3 * Real.pi / 2)) = 0 := by
  have h := trig_4_6 (Real.pi / 4 + ψ)
  have harg : ((Real.pi) - (3 * Real.pi / 2)) = ((Real.pi) - (3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_4_7 (ψ : ℝ) : Real.cos ((Real.pi) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = -Real.sin (Real.pi / 4 + ψ) := by
  have h := trig_4_7 (Real.pi / 4 + ψ)
  have harg : ((Real.pi) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = ((Real.pi) - ((Real.pi / 4 + ψ) + 3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_5_6 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ + Real.pi) - (3 * Real.pi / 2)) = Real.sin (Real.pi / 4 + ψ) := by
  have h := trig_5_6 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ + Real.pi) - (3 * Real.pi / 2)) = (((Real.pi / 4 + ψ) + Real.pi) - (3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_5_7 (ψ : ℝ) : Real.cos ((Real.pi / 4 + ψ + Real.pi) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = 0 := by
  have h := trig_5_7 (Real.pi / 4 + ψ)
  have harg : ((Real.pi / 4 + ψ + Real.pi) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = (((Real.pi / 4 + ψ) + Real.pi) - ((Real.pi / 4 + ψ) + 3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
lemma trigP_6_7 (ψ : ℝ) : Real.cos ((3 * Real.pi / 2) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = Real.cos (Real.pi / 4 + ψ) := by
  have h := trig_6_7 (Real.pi / 4 + ψ)
  have harg : ((3 * Real.pi / 2) - (Real.pi / 4 + ψ + 3 * Real.pi / 2)) = ((3 * Real.pi / 2) - ((Real.pi / 4 + ψ) + 3 * Real.pi / 2)) := by ring
  rw [harg]
  simpa using h
end
end Sphere.Work.M546.Reused
