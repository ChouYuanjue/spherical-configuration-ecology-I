import SphereWork.M545.Main1

/-!
# M545：最终不等式的三部分

在弧的端点 `Z` 处：步距二行之和 `LA(m, w)` 不超过 `½∑Δ_k² + 64Θ⁶`，其中
`Δ_k = G_{k,k+2} - G_{k+4,k+6}`；步距二边的罚项部分至少 `(Hβ/8)∑Δ_k² - 64ε_AΘ²`；
其余边的罚项部分至少 `-8PΘ²`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section parts
variable {Z : Points 8} (hZ : ∀ i, ‖Z i‖ = 1) {r : ℝ} (hdd : ∀ i, ‖dd Z i‖ ≤ r) (hr : r < 1)
  {Θ : ℝ} (hΘ : ∀ i, th Z i ≤ Θ) (hΘ1 : Θ ≤ 1)
include hZ hdd hr hΘ

omit hZ hdd hr in
theorem th_abs (i : Fin 8) : |th Z i| ≤ Θ := by
  rw [abs_of_nonneg (th_nonneg i)]; exact hΘ i

/-- `T'(1)` 与对称差商之差。 -/
theorem edge_one_sub (i j : Fin 8) :
    |edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) i j -
      (⟪Z i, Z j⟫ - ⟪Z (i + 4), Z (j + 4)⟫) / 2| ≤ 8 * Θ ^ 2 := by
  have h := PT1_one_sub (mm_unit hZ hdd hr i) (nn_norm_le i) (mm_nn_inner hZ i)
    (mm_unit hZ hdd hr j) (nn_norm_le j) (mm_nn_inner hZ j)
    (th_abs hΘ i) (th_abs hΘ j)
  have e1 := Tt1_one hZ i j
  have e2 := Tt_one hZ i j
  have e3 := Tt_neg_one hZ i j
  unfold Tt1 at e1; unfold Tt at e2 e3
  rw [e1, e2, e3] at h
  exact h

include hΘ1 in
/-- 步距二行平方和的界。 -/
theorem LA_le : LA (mm Z) (fun i => th Z i • nn Z i) ≤
    (1 / 2) * ∑ k, (⟪Z k, Z (k + 2)⟫ - ⟪Z (k + 4), Z (k + 4 + 2)⟫) ^ 2 + 64 * Θ ^ 6 := by
  have hΘ0 : 0 ≤ Θ := (th_nonneg 0).trans (hΘ 0)
  have hterm : ∀ k : Fin 8, edgeD (mm Z) (fun i => th Z i • nn Z i) k (k + 2) ^ 2 ≤
      (1 / 2) * (⟪Z k, Z (k + 2)⟫ - ⟪Z (k + 4), Z (k + 4 + 2)⟫) ^ 2 + 8 * Θ ^ 6 := by
    intro k
    have hB : |⟪mm Z k, nn Z (k + 2)⟫| ≤ 1 := by
      have := inner_le_mul (le_of_eq (mm_unit hZ hdd hr k)) (nn_norm_le (Z := Z) (k + 2))
      linarith
    have hC : |⟪nn Z k, mm Z (k + 2)⟫| ≤ 1 := by
      have := inner_le_mul (nn_norm_le (Z := Z) k) (le_of_eq (mm_unit hZ hdd hr (k + 2)))
      linarith
    have h := PT_odd (th_nonneg k) (th_nonneg (k + 2)) (hΘ k) (hΘ (k + 2)) hΘ1 hB hC
    have e1 := Tt1_zero (Z := Z) k (k + 2)
    have e2 := Tt_one hZ k (k + 2)
    have e3 := Tt_neg_one hZ k (k + 2)
    unfold Tt1 at e1; unfold Tt at e2 e3
    rw [e1, e2, e3, show k + 2 + 4 = k + 4 + 2 by abel] at h
    set a := (⟪Z k, Z (k + 2)⟫ - ⟪Z (k + 4), Z (k + 4 + 2)⟫) / 2
    set b := edgeD (mm Z) (fun i => th Z i • nn Z i) k (k + 2)
    have h3 : (a - b) ^ 2 ≤ (2 * Θ ^ 3) ^ 2 := by
      rw [abs_le] at h
      nlinarith [h.1, h.2]
    have h2 : b ^ 2 ≤ 2 * a ^ 2 + 2 * (2 * Θ ^ 3) ^ 2 := by
      nlinarith [sq_nonneg (2 * a - b)]
    have : 2 * a ^ 2 = (1 / 2) * (⟪Z k, Z (k + 2)⟫ - ⟪Z (k + 4), Z (k + 4 + 2)⟫) ^ 2 := by
      simp only [a]; ring
    nlinarith
  unfold LA
  have h8 : ∑ _k : Fin 8, 8 * Θ ^ 6 = 64 * Θ ^ 6 := by simp; ring
  calc ∑ k, edgeD (mm Z) (fun i => th Z i • nn Z i) k (k + 2) ^ 2
      ≤ ∑ k, ((1 / 2) * (⟪Z k, Z (k + 2)⟫ - ⟪Z (k + 4), Z (k + 4 + 2)⟫) ^ 2 + 8 * Θ ^ 6) :=
        sum_le_sum fun k _ => hterm k
    _ = (1 / 2) * ∑ k, (⟪Z k, Z (k + 2)⟫ - ⟪Z (k + 4), Z (k + 4 + 2)⟫) ^ 2 + 64 * Θ ^ 6 := by
        rw [sum_add_distrib, ← mul_sum, h8]

variable {c H M β εA : ℝ} (hc : 0 < c) (hH : 0 < H)
  (hA : ∀ m, |pen c H M ⟪Z m, Z (m + 2)⟫ - β| ≤ εA) (hεA : εA ≤ β / 2)
include hc hH hA hεA

/-- 步距二边的罚项部分。 -/
theorem A_part :
    H * β / 8 * ∑ k, (⟪Z k, Z (k + 2)⟫ - ⟪Z (k + 4), Z (k + 4 + 2)⟫) ^ 2 - 64 * εA * Θ ^ 2 ≤
      ∑ k, (pen c H M ⟪Z k, Z (k + 2)⟫ - β) *
        edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) k (k + 2) := by
  set x : Fin 8 → ℝ := fun k => ⟪Z k, Z (k + 2)⟫ with hx
  set g : Fin 8 → ℝ := fun k => pen c H M (x k) - β with hg
  have hx4 : ∀ k, ⟪Z (k + 4), Z (k + 4 + 2)⟫ = x (k + 4) := fun k => rfl
  have hεA0 : 0 ≤ εA := (abs_nonneg _).trans (hA 0)
  -- 主项
  have hmain : ∑ k, g k * ((x k - x (k + 4)) / 2) ≥
      H * β / 8 * ∑ k, (x k - x (k + 4)) ^ 2 := by
    have e : ∑ k, g k * ((x k - x (k + 4)) / 2) =
        (1 / 2) * ∑ k, g k * (x k - x (k + 4)) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e, pairA g x]
    have hterm : ∀ k, H * (β / 2) * (x k - x (k + 4)) ^ 2 ≤
        (g k - g (k + 4)) * (x k - x (k + 4)) := by
      intro k
      have h1 := pen_mono (M := M) hc hH (x k) (x (k + 4))
      have h2 : β / 2 ≤ min (pen c H M (x k)) (pen c H M (x (k + 4))) := by
        have a1 := hA k; have a2 := hA (k + 4)
        rw [abs_le] at a1 a2
        exact le_min (by simp only [hx] at a1 ⊢; linarith [a1.1])
          (by simp only [hx] at a2 ⊢; linarith [a2.1])
      have h3 : H * (β / 2) * (x k - x (k + 4)) ^ 2 ≤
          H * min (pen c H M (x k)) (pen c H M (x (k + 4))) * (x k - x (k + 4)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hH.le) (sq_nonneg _)
      have e2 : g k - g (k + 4) = pen c H M (x k) - pen c H M (x (k + 4)) := by
        simp only [hg]; ring
      rw [e2]; linarith
    have := sum_le_sum fun k (_ : k ∈ univ) => hterm k
    rw [← mul_sum] at this
    nlinarith
  -- 余项
  have hrem : ∀ k, |g k * edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) k (k + 2) -
      g k * ((x k - x (k + 4)) / 2)| ≤ εA * (8 * Θ ^ 2) := by
    intro k
    rw [← mul_sub, abs_mul]
    have h1 := edge_one_sub hZ hdd hr hΘ k (k + 2)
    rw [show k + 2 + 4 = k + 4 + 2 by abel] at h1
    exact mul_le_mul (hA k) h1 (abs_nonneg _) hεA0
  have hsum : |∑ k, (g k * edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) k (k + 2) -
      g k * ((x k - x (k + 4)) / 2))| ≤ 8 * (εA * (8 * Θ ^ 2)) := by
    have h8 : ∑ _k : Fin 8, εA * (8 * Θ ^ 2) = 8 * (εA * (8 * Θ ^ 2)) := by simp
    rw [← h8]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hrem k)
  rw [sum_sub_distrib, abs_le] at hsum
  show H * β / 8 * ∑ k, (x k - x (k + 4)) ^ 2 - 64 * εA * Θ ^ 2 ≤
    ∑ k, g k * edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) k (k + 2)
  nlinarith [hsum.1]

end parts

section nonA
variable {Z : Points 8} (hZ : ∀ i, ‖Z i‖ = 1) {r : ℝ} (hdd : ∀ i, ‖dd Z i‖ ≤ r) (hr : r < 1)
  {Θ : ℝ} (hΘ : ∀ i, th Z i ≤ Θ) {c H M P : ℝ} (hc : 0 < c) (hH : 0 < H)
  (hP : ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), pen c H M ⟪Z i, Z j⟫ ≤ P)
include hZ hdd hr hΘ hc hH hP

/-- 其余边的罚项部分。 -/
theorem nonA_part :
    -(8 * P * Θ ^ 2) ≤ ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
      pen c H M ⟪Z i, Z j⟫ * edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) i j := by
  set a : Fin 8 → Fin 8 → ℝ := fun i j => ⟪Z i, Z j⟫ with ha
  set G : Fin 8 → Fin 8 → ℝ := fun i j => if isA i j then 0 else pen c H M (a i j) with hG
  -- 主项非负
  have hmain : 0 ≤ ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
      pen c H M (a i j) * ((a i j - a (i + 4) (j + 4)) / 2) := by
    have e1 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
        pen c H M (a i j) * ((a i j - a (i + 4) (j + 4)) / 2) =
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
          G i j * ((a i j - a (i + 4) (j + 4)) / 2) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : i < j <;> by_cases h2 : isA i j <;> simp [hG, h1, h2]
    rw [e1, sum_lt_half _ (fun i j => by
      simp only [hG, ha]
      rw [real_inner_comm (Z i), real_inner_comm (Z (i + 4))]
      by_cases h : isA i j
      · simp [h, isA_symm h]
      · have h' : ¬ isA j i := fun h2 => h (isA_symm h2)
        simp [h, h'])]
    have e2 : ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i),
        G i j * ((a i j - a (i + 4) (j + 4)) / 2) =
        (1 / 2) * ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i),
          G i j * (a i j - a (i + 4) (j + 4)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e2, pairNe G a]
    have hnn : 0 ≤ ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i),
        (G i j - G (i + 4) (j + 4)) * (a i j - a (i + 4) (j + 4)) := by
      refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      by_cases h : isA i j
      · have h4 : isA (i + 4) (j + 4) := (isA_four i j).mpr h
        simp [hG, h, h4]
      · have h4 : ¬ isA (i + 4) (j + 4) := fun h2 => h ((isA_four i j).mp h2)
        simp only [hG, h, h4, ite_false]
        have := pen_mono (M := M) hc hH (a i j) (a (i + 4) (j + 4))
        have hmin : 0 ≤ H * min (pen c H M (a i j)) (pen c H M (a (i + 4) (j + 4))) *
            (a i j - a (i + 4) (j + 4)) ^ 2 :=
          mul_nonneg (mul_nonneg hH.le (le_min (pen_pos hc _).le (pen_pos hc _).le))
            (sq_nonneg _)
        linarith
    positivity
  -- 余项
  have hrem : ∀ i j, |pen c H M (a i j) *
      edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) i j -
      pen c H M (a i j) * ((a i j - a (i + 4) (j + 4)) / 2)| ≤
      pen c H M (a i j) * (8 * Θ ^ 2) := by
    intro i j
    rw [← mul_sub, abs_mul, abs_of_pos (pen_pos hc _)]
    exact mul_le_mul_of_nonneg_left (edge_one_sub hZ hdd hr hΘ i j) (pen_pos hc _).le
  have hsum : |∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
      (pen c H M (a i j) * edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) i j -
        pen c H M (a i j) * ((a i j - a (i + 4) (j + 4)) / 2))| ≤ P * (8 * Θ ^ 2) := by
    have h1 : |∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
        (pen c H M (a i j) * edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) i j -
          pen c H M (a i j) * ((a i j - a (i + 4) (j + 4)) / 2))| ≤
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
          pen c H M (a i j) * (8 * Θ ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hrem i j)
    have e : ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
        pen c H M (a i j) * (8 * Θ ^ 2) =
        (∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), pen c H M (a i j)) *
          (8 * Θ ^ 2) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [sum_mul]
    rw [e] at h1
    have h2 : 0 ≤ 8 * Θ ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_right hP h2
    linarith
  simp only [sum_sub_distrib] at hsum
  rw [abs_le] at hsum
  nlinarith [hsum.1]

end nonA

end Sphere.Work.M545
