import SphereWork.M545.Pdir

/-!
# M545：罚项力的总量

把驻点式投影到指向编码的切向量：对内积不小于 `M - δ/2` 的边，`edgeD ≤ -δ/4`；
其余边的罚项力至多 `c e^{-Hδ/2}`。原势的一阶变分至多 `O(r)`，故全部罚项力之和
为 `O(r/δ)` 加指数小量。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

theorem optEight_le (i j : Fin 8) (hij : i < j) : ⟪optEight i, optEight j⟫ ≤ codeQ := by
  obtain ⟨hzz, hRR, hz, hc⟩ := code_facts
  have hq := q_bounds
  rw [optEight_ring8, ip_ring8 hz hz hz hz hc]
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [tab, Qp, Qm] <;> nlinarith

section forces
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {cf : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = cf + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j)

include hf hpos in
/-- 原势一阶变分的粗略界。 -/
theorem firstVar_bound {Y v : Points 8} (hYn : ∀ i, ‖Y i‖ = 1)
    (hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1) {s : ℝ} (hv : ∀ i, ‖v i‖ ≤ s) :
    |firstVar f Y v| ≤ 28 * (Fm w lam * (2 * s)) := by
  unfold firstVar
  rw [← sum_pairs_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hij := (mem_filter.mp hj).2
  rw [deriv_f hf (hY1 i j hij), abs_mul]
  have h1 := fd_bound w lam hpos (hY1 i j hij).le
  have h2 := edgeD_bound hYn hv i j
  have h3 : |fd w lam ⟪Y i, Y j⟫| ≤ Fm w lam := by rw [abs_of_nonneg h1.1]; exact h1.2
  exact mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3)

variable {c H M δ : ℝ} (hc : 0 < c) (hH : 0 < H)
  {Y : Points 8} (hYn : ∀ i, ‖Y i‖ = 1) (hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1)
  (hst : ∀ v, Tangent Y v → firstVar f Y v +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j = 0)

include hf hpos hc hH hYn hY1 hst in
/-- 全部罚项力之和的界。 -/
theorem force_total {r : ℝ} (hδ : 0 < δ) (hr : ∀ i, ‖optEight i - Y i‖ ≤ r) (hr2 : r ≤ 2)
    (hrδ : 2 * r ^ 2 ≤ δ / 4) (hMq : M = codeQ + δ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ ≤
      4 / δ * (28 * (Fm w lam * (2 * (2 * r))) +
        28 * ((δ / 4 + 4 * r) * (c * Real.exp (-(H * (δ / 2)))))) := by
  set v := pdir Y optEight with hvdef
  have htan : Tangent Y v := pdir_tangent hYn optEight_norm
  have hv : ∀ i, ‖v i‖ ≤ 2 * r := pdir_norm_le hYn hr2 hr
  have hfv := firstVar_bound hf hpos hYn hY1 hv
  have hs := hst v htan
  set P0 := c * Real.exp (-(H * (δ / 2))) with hP0
  have hP0n : 0 ≤ P0 := by positivity
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  -- 逐边的界
  have hedge : ∀ i j, i < j → pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j ≤
      -(δ / 4) * pen c H M ⟪Y i, Y j⟫ + (δ / 4 + 4 * r) * P0 := by
    intro i j hij
    have hp := pen_pos (H := H) (M := M) hc ⟪Y i, Y j⟫
    have hb := pdir_edgeD_bound hYn hr i j
    have hO := optEight_le i j hij
    have he2 := edgeD_bound hYn hv i j
    by_cases hnear : M - δ / 2 ≤ ⟪Y i, Y j⟫
    · have : edgeD Y v i j ≤ -(δ / 4) := by
        rw [abs_le] at hb; linarith [hb.2]
      have h1 : pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j ≤ pen c H M ⟪Y i, Y j⟫ * (-(δ / 4)) :=
        mul_le_mul_of_nonneg_left this hp.le
      have h2 : 0 ≤ (δ / 4 + 4 * r) * P0 := by positivity
      linarith
    · have hle := pen_le (t := ⟪Y i, Y j⟫) (M := M) hc hH (δ := δ / 2) (by linarith)
      have h1 : edgeD Y v i j ≤ 4 * r := by rw [abs_le] at he2; linarith [he2.2]
      have h2 : pen c H M ⟪Y i, Y j⟫ * (edgeD Y v i j + δ / 4) ≤
          pen c H M ⟪Y i, Y j⟫ * (4 * r + δ / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
      have h3 : pen c H M ⟪Y i, Y j⟫ * (4 * r + δ / 4) ≤ P0 * (4 * r + δ / 4) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      nlinarith
  have hsum := sum_pairs_le hedge
  rw [show (∑ i : Fin 8, ∑ j ∈ univ.filter (fun j => i < j),
      (-(δ / 4) * pen c H M ⟪Y i, Y j⟫ + (δ / 4 + 4 * r) * P0)) =
      -(δ / 4) * ∑ i : Fin 8, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ +
        28 * ((δ / 4 + 4 * r) * P0) by
    rw [← sum_pairs_const, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]] at hsum
  rw [abs_le] at hfv
  set P := ∑ i : Fin 8, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ with hPdef
  set X := 28 * (Fm w lam * (2 * (2 * r))) + 28 * ((δ / 4 + 4 * r) * P0) with hX
  have key : δ / 4 * P ≤ X := by linarith [hfv.1]
  calc P = 4 / δ * (δ / 4 * P) := by field_simp
    _ ≤ 4 / δ * X := mul_le_mul_of_nonneg_left key (by positivity)

end forces

end Sphere.Work.M545
