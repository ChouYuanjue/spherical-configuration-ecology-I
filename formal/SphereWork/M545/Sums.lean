import SphereWork.M545.Mult

/-!
# M545：边上的和

对称函数在无序边 `i < j` 上的和等于有序对 `j ≠ i` 上和的一半；后者在下标同时平移下不变。
八条步距二边 `(k, k+2)` 从无序边中分出。一阶变分写成逐点的梯度内积
`∑_{i<j} h(⟪Y_i, Y_j⟫) edgeD = ∑_i ⟪v_i, ∑_{j≠i} h(⟪Y_i, Y_j⟫) Y_j⟫`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section pairs
variable {n : ℕ}

theorem sum_gt_eq (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F j i =
      ∑ i, ∑ j ∈ univ.filter (fun j => j < i), F i j := by
  simp only [sum_filter]
  rw [sum_comm]

theorem sum_ne_split (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j +
        ∑ i, ∑ j ∈ univ.filter (fun j => j < i), F i j := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne', not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne, not_lt.mpr h.le]

/-- 对称函数在无序边上的和是有序对和的一半。 -/
theorem sum_lt_half (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j =
      (1 / 2) * ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j := by
  have h2 : ∑ i, ∑ j ∈ univ.filter (fun j => j < i), F i j =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j := by
    rw [← sum_gt_eq]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hF j i
  rw [sum_ne_split, h2]
  ring

/-- 有序对和在交换两下标时不变。 -/
theorem sum_ne_swap (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F j i =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

end pairs

/-- 有序对和在下标同时平移时不变。 -/
theorem sum_ne_shift (F : Fin 8 → Fin 8 → ℝ) (s : Fin 8) :
    ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F (i + s) (j + s) =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j := by
  simp only [sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun j => ?_
  simp only [Equiv.coe_addRight, ne_eq, add_left_inj]

/-! ## 步距二边 -/

/-- 步距二边。 -/
def isA (i j : Fin 8) : Prop := j = i + 2 ∨ i = j + 2

instance : DecidableRel isA := fun i j => by unfold isA; infer_instance

theorem isA_symm {i j : Fin 8} (h : isA i j) : isA j i := h.symm

theorem sum_lt_split (F : Fin 8 → Fin 8 → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ isA i j), F i j +
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), F i j := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : isA i j <;> simp [h1, h2]

/-- 无序步距二边上的和。 -/
theorem sum_A_eq (F : Fin 8 → Fin 8 → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ isA i j), F i j = ∑ k, F k (k + 2) := by
  simp only [sum_filter]
  simp only [Fin.sum_univ_eight]
  simp (config := { decide := true })
  rw [hF 6 0, hF 7 1]
  ring

/-! ## 梯度形式 -/

/-- 一阶变分的梯度形式。 -/
theorem fsum_grad {n : ℕ} (h : ℝ → ℝ) (Y v : Points n) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), h ⟪Y i, Y j⟫ * edgeD Y v i j =
      ∑ i, ⟪v i, ∑ j ∈ univ.filter (fun j => j ≠ i), h ⟪Y i, Y j⟫ • Y j⟫ := by
  rw [sum_lt_half (fun i j => h ⟪Y i, Y j⟫ * edgeD Y v i j) (fun i j => by
    rw [real_inner_comm (Y i), edgeD_symm])]
  have e1 : ∀ i j, h ⟪Y i, Y j⟫ * edgeD Y v i j =
      h ⟪Y i, Y j⟫ * ⟪v i, Y j⟫ + h ⟪Y j, Y i⟫ * ⟪v j, Y i⟫ := by
    intro i j
    unfold edgeD
    rw [real_inner_comm (Y j) (Y i), real_inner_comm (Y i) (v j)]
    ring
  simp only [e1, sum_add_distrib]
  rw [sum_ne_swap (fun i j => h ⟪Y i, Y j⟫ * ⟪v i, Y j⟫)]
  have e2 : ∀ i, ⟪v i, ∑ j ∈ univ.filter (fun j => j ≠ i), h ⟪Y i, Y j⟫ • Y j⟫ =
      ∑ j ∈ univ.filter (fun j => j ≠ i), h ⟪Y i, Y j⟫ * ⟪v i, Y j⟫ := by
    intro i
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]
  simp only [e2]
  ring

/-- 步距二边之和的梯度形式。 -/
theorem sumA_grad (Y v : Points 8) :
    ∑ k, edgeD Y v k (k + 2) = ∑ i, ⟪v i, Y (i + 2) + Y (i + 6)⟫ := by
  unfold edgeD
  rw [sum_add_distrib]
  have h : ∑ k : Fin 8, ⟪Y k, v (k + 2)⟫ = ∑ i : Fin 8, ⟪v i, Y (i + 6)⟫ := by
    refine Fintype.sum_equiv (Equiv.addRight 2) _ _ fun k => ?_
    simp only [Equiv.coe_addRight]
    rw [real_inner_comm, show k + 2 + 6 = k by
      rw [add_assoc, show (2 : Fin 8) + 6 = 0 from rfl, add_zero]]
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_add_right]

end Sphere.Work.M545
