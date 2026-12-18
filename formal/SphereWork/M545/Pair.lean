import SphereWork.M545.HalfArc

/-!
# M545：半转配对与奇和

对半转对称的点组 `m` 与奇切向场 `w`，`∑_{i<j} h(⟪m_i, m_j⟫) edgeD = 0` 且步距二行之和为零。
罚项力 `λ(t) = c e^{H(t - M)}` 单调，故 `(λ(x) - λ(y))(x - y) ≥ H min(λ(x), λ(y)) (x - y)²`；
对配对边求和，`∑ λ_e (G_e - G_{σe}) / 2 = ∑ (λ_e - λ_{σe})(G_e - G_{σe}) / 4 ≥ 0`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-! ## 奇和为零 -/

section odd
variable {m v : Points 8} (hm : ∀ i, m (i + 4) = tau (m i)) (hv : ∀ i, v (i + 4) = -tau (v i))
include hm hv

theorem edgeD_four (i j : Fin 8) : edgeD m v (i + 4) (j + 4) = -edgeD m v i j := by
  unfold edgeD
  rw [hm, hm, hv, hv, inner_neg_left, inner_neg_right, inner_tau, inner_tau]
  ring

theorem odd_sum_zero (h : ℝ → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), h ⟪m i, m j⟫ * edgeD m v i j = 0 := by
  rw [sum_lt_half _ (fun i j => by rw [real_inner_comm, edgeD_symm])]
  have hs := sum_ne_shift (fun i j => h ⟪m i, m j⟫ * edgeD m v i j) 4
  have e : ∀ i j, h ⟪m (i + 4), m (j + 4)⟫ * edgeD m v (i + 4) (j + 4) =
      -(h ⟪m i, m j⟫ * edgeD m v i j) := fun i j => by
    rw [hm, hm, inner_tau, edgeD_four hm hv]; ring
  simp only [e, sum_neg_distrib] at hs
  linarith

theorem oddA_sum_zero : ∑ k, edgeD m v k (k + 2) = 0 := by
  have hs : ∑ k, edgeD m v (k + 4) (k + 4 + 2) = ∑ k, edgeD m v k (k + 2) :=
    Fintype.sum_equiv (Equiv.addRight 4) _ _ fun k => by simp
  have e : ∀ k : Fin 8, edgeD m v (k + 4) (k + 4 + 2) = -edgeD m v k (k + 2) := fun k => by
    rw [show k + 4 + 2 = k + 2 + 4 by abel, edgeD_four hm hv]
  simp only [e, sum_neg_distrib] at hs
  linarith

end odd

/-! ## 罚项力的单调性 -/

theorem pen_mono {c H M : ℝ} (hc : 0 < c) (hH : 0 < H) (x y : ℝ) :
    H * min (pen c H M x) (pen c H M y) * (x - y) ^ 2 ≤
      (pen c H M x - pen c H M y) * (x - y) := by
  have key : ∀ a b : ℝ, b ≤ a → H * pen c H M b * (a - b) ^ 2 ≤
      (pen c H M a - pen c H M b) * (a - b) := by
    intro a b hab
    have h1 : pen c H M a = pen c H M b * Real.exp (H * (a - b)) := by
      unfold pen; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 := Real.add_one_le_exp (H * (a - b))
    have hp := pen_pos (H := H) (M := M) hc b
    rw [h1]
    have : H * (a - b) ≤ Real.exp (H * (a - b)) - 1 := by linarith
    have hab' : 0 ≤ a - b := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hp.le hab')
    nlinarith
  rcases le_total y x with h | h
  · have := key x y h
    have hmin : min (pen c H M x) (pen c H M y) ≤ pen c H M y := min_le_right _ _
    have : H * min (pen c H M x) (pen c H M y) * (x - y) ^ 2 ≤ H * pen c H M y * (x - y) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hH.le) (sq_nonneg _)
    linarith
  · have := key y x h
    have hmin : min (pen c H M x) (pen c H M y) ≤ pen c H M x := min_le_left _ _
    have : H * min (pen c H M x) (pen c H M y) * (x - y) ^ 2 ≤ H * pen c H M x * (x - y) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hH.le) (sq_nonneg _)
    have e1 : (x - y) ^ 2 = (y - x) ^ 2 := by ring
    have e2 : (pen c H M x - pen c H M y) * (x - y) = (pen c H M y - pen c H M x) * (y - x) := by
      ring
    rw [e1] at this; rw [e2]
    linarith

/-! ## 配对和 -/

/-- 步距二边的配对。 -/
theorem pairA (g x : Fin 8 → ℝ) :
    ∑ k, g k * (x k - x (k + 4)) = (1 / 2) * ∑ k, (g k - g (k + 4)) * (x k - x (k + 4)) := by
  have hs : ∑ k, g k * x (k + 4) = ∑ k, g (k + 4) * x k := by
    refine Fintype.sum_equiv (Equiv.addRight 4) _ _ fun k => ?_
    simp [fin_add_four_four]
  have hs2 : ∑ k, g (k + 4) * x (k + 4) = ∑ k, g k * x k :=
    Fintype.sum_equiv (Equiv.addRight 4) _ _ fun k => by simp
  have e1 : ∑ k, g k * (x k - x (k + 4)) = ∑ k, g k * x k - ∑ k, g k * x (k + 4) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, (g k - g (k + 4)) * (x k - x (k + 4)) =
      ∑ k, g k * x k - ∑ k, g k * x (k + 4) - ∑ k, g (k + 4) * x k +
        ∑ k, g (k + 4) * x (k + 4) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e1, e2, hs, hs2]
  ring

/-- 有序对上的配对。 -/
theorem pairNe (G X : Fin 8 → Fin 8 → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G i j * (X i j - X (i + 4) (j + 4)) =
      (1 / 2) * ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i),
        (G i j - G (i + 4) (j + 4)) * (X i j - X (i + 4) (j + 4)) := by
  have hs : ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G i j * X (i + 4) (j + 4) =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G (i + 4) (j + 4) * X i j := by
    have := sum_ne_shift (fun i j => G (i + 4) (j + 4) * X i j) 4
    simp only [fin_add_four_four] at this
    exact this
  have hs2 : ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G (i + 4) (j + 4) * X (i + 4) (j + 4) =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G i j * X i j :=
    sum_ne_shift (fun i j => G i j * X i j) 4
  have e1 : ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G i j * (X i j - X (i + 4) (j + 4)) =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G i j * X i j -
        ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G i j * X (i + 4) (j + 4) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i),
      (G i j - G (i + 4) (j + 4)) * (X i j - X (i + 4) (j + 4)) =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G i j * X i j -
        ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G i j * X (i + 4) (j + 4) -
        ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G (i + 4) (j + 4) * X i j +
        ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), G (i + 4) (j + 4) * X (i + 4) (j + 4) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e1, e2, hs, hs2]
  ring

theorem isA_four (i j : Fin 8) : isA (i + 4) (j + 4) ↔ isA i j := by
  unfold isA
  constructor
  · rintro (h | h)
    · left; have := congrArg (· + 4) h; simp only [fin_add_four_four] at this
      rw [this]; abel
    · right; have := congrArg (· + 4) h; simp only [fin_add_four_four] at this
      rw [this]; abel
  · rintro (h | h)
    · left; rw [h]; abel
    · right; rw [h]; abel

end Sphere.Work.M545
