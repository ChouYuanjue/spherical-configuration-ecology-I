import SphereWork.M545.Force2

/-!
# M545：步距二边的罚项力

把驻点式投影到第 `m` 个近似对偶方向：其步距二行为单位向量加 `O(dist)`，原势项为
`-β_f` 加 `O(dist)`，步距二以外的力之和已知很小。于是每条步距二边的罚项力为
`β_f + O(dist) + O(其余力)`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section forces
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {cf : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = cf + ∑ j, w j * expPot (lam j) t)
  {c H M : ℝ} (hc : 0 < c)
  {Y : Points 8} (hYn : ∀ i, ‖Y i‖ = 1) (hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1)
  (hst : ∀ v, Tangent Y v → firstVar f Y v +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j = 0)
  {β K K' Cu d : ℝ} (hβ : 0 ≤ β) (hK' : 0 ≤ K') (hCu0 : 0 ≤ Cu) (hd : 0 ≤ d)
  (hTg : ∀ i, ‖Tg w lam β Y i‖ ≤ K * d)
  (hud : ∀ m j, |edgeD Y (ud m Y) j (j + 2) - (if j = m then 1 else 0)| ≤ K' * d)
  (hCu : ∀ m, ‖ud m Y‖ ≤ Cu)

include hf hc hYn hY1 hst hβ hK' hCu0 hd hTg hud hCu in
/-- 每条步距二边的罚项力接近 `β`。 -/
theorem force_A {P Λ : ℝ}
    (hP : ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), pen c H M ⟪Y i, Y j⟫ ≤ P)
    (hΛ : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ ≤ Λ) (m : Fin 8) :
    |pen c H M ⟪Y m, Y (m + 2)⟫ - β| ≤
      8 * (Cu * (K * d)) + β * (8 * (K' * d)) + Λ * (K' * d) + P * (2 * Cu) := by
  set v := ud m Y with hvdef
  have htan : Tangent Y v := ud_tangent hYn m
  have hv : ∀ i, ‖v i‖ ≤ Cu := ud_pt_le hCu m
  set ε : Fin 8 → ℝ := fun j => edgeD Y v j (j + 2) - (if j = m then 1 else 0) with hεdef
  have hε : ∀ j, |ε j| ≤ K' * d := fun j => hud m j
  have hrow : ∀ j, edgeD Y v j (j + 2) = (if j = m then 1 else 0) + ε j := by
    intro j; rw [hεdef]; ring
  -- 步距二部分
  have hsA : ∑ j, pen c H M ⟪Y j, Y (j + 2)⟫ * edgeD Y v j (j + 2) =
      pen c H M ⟪Y m, Y (m + 2)⟫ + ∑ j, pen c H M ⟪Y j, Y (j + 2)⟫ * ε j := by
    simp only [hrow, mul_add, sum_add_distrib]
    congr 1
    simp
  have hεsum : |∑ j, pen c H M ⟪Y j, Y (j + 2)⟫ * ε j| ≤ Λ * (K' * d) := by
    have h1 : |∑ j, pen c H M ⟪Y j, Y (j + 2)⟫ * ε j| ≤
        ∑ j, pen c H M ⟪Y j, Y (j + 2)⟫ * (K' * d) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_pos (pen_pos hc _)]
      exact mul_le_mul_of_nonneg_left (hε j) (pen_pos hc _).le
    rw [← sum_mul] at h1
    have h2 := (sumA_pen_le c H M hc Y).trans hΛ
    have h3 : 0 ≤ K' * d := by positivity
    nlinarith
  -- 其余部分
  have hsC : |∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
      pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j| ≤ P * (2 * Cu) := by
    have h1 : |∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
        pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j| ≤
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
          pen c H M ⟪Y i, Y j⟫ * (2 * Cu) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_pos (pen_pos hc _)]
      exact mul_le_mul_of_nonneg_left (edgeD_bound hYn hv i j) (pen_pos hc _).le
    have e : ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
        pen c H M ⟪Y i, Y j⟫ * (2 * Cu) =
        (∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), pen c H M ⟪Y i, Y j⟫) *
          (2 * Cu) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [sum_mul]
    rw [e] at h1
    have h3 : 0 ≤ 2 * Cu := by positivity
    nlinarith
  -- 原势部分
  have hfv := firstVar_split hf hY1 (β := β) v htan
  have hT := Tg_pair_bound hTg hv
  have hrowsum : ∑ j, edgeD Y v j (j + 2) = 1 + ∑ j, ε j := by
    simp only [hrow, sum_add_distrib]
    simp
  have hεtot : |∑ j, ε j| ≤ 8 * (K' * d) := by
    have h8 : ∑ _j : Fin 8, K' * d = 8 * (K' * d) := by simp
    rw [← h8]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hε j)
  have hst' := hst v htan
  rw [sum_split_pen, hsA, hfv, hrowsum] at hst'
  rw [abs_le] at hT hεtot hεsum hsC ⊢
  constructor <;> nlinarith [hT.1, hT.2, hεtot.1, hεtot.2, hεsum.1, hεsum.2, hsC.1, hsC.2]

end forces

end Sphere.Work.M545
