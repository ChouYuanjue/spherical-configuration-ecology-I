import SphereWork.M545.Grad

/-!
# M545：指向目标点组的切向量与边和的计数

`pdir Y B = (B - Y) + (‖B - Y‖²/2) Y` 在单位点组 `Y` 处是切向量，且
`edgeD Y (pdir Y B) = ⟪B_i, B_j⟫ - ⟪Y_i, Y_j⟫ - ⟪D_i, D_j⟫ + ⟪Y_i, Y_j⟫(‖D_i‖² + ‖D_j‖²)/2`，
其中 `D = B - Y`；故当 `‖D_i‖ ≤ r` 时它与目标内积差只差 `2r²`。另给出逐边不等式求和、
二十八条与二十条边的计数，以及原势导数的界。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-! ## 指向目标的切向量 -/

def pdir (Y B : Points 8) : Points 8 := fun i => (B i - Y i) + (‖B i - Y i‖ ^ 2 / 2) • Y i

theorem norm_sub_sq_unit {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - x‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by
  rw [norm_sub_sq_real, hx, hy, real_inner_comm]; ring

theorem pdir_tangent {Y B : Points 8} (hY : ∀ i, ‖Y i‖ = 1) (hB : ∀ i, ‖B i‖ = 1) :
    Tangent Y (pdir Y B) := by
  intro i
  unfold pdir
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hY i, norm_sub_sq_unit (hY i) (hB i)]
  ring

theorem pdir_edgeD (Y B : Points 8) (i j : Fin 8) :
    edgeD Y (pdir Y B) i j = ⟪B i, B j⟫ - ⟪Y i, Y j⟫ - ⟪B i - Y i, B j - Y j⟫ +
      ⟪Y i, Y j⟫ * (‖B i - Y i‖ ^ 2 + ‖B j - Y j‖ ^ 2) / 2 := by
  unfold edgeD pdir
  generalize hDi : B i - Y i = Di
  generalize hDj : B j - Y j = Dj
  have hBi : B i = Y i + Di := by rw [← hDi]; abel
  have hBj : B j = Y j + Dj := by rw [← hDj]; abel
  rw [hBi, hBj]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (Y j) Di, real_inner_comm (Y j) (Y i)]
  ring

theorem inner_unit_le {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |⟪x, y⟫| ≤ 1 := by
  have := abs_real_inner_le_norm x y
  rwa [hx, hy, mul_one] at this

theorem pdir_edgeD_bound {Y B : Points 8} (hY : ∀ i, ‖Y i‖ = 1) {r : ℝ}
    (hr : ∀ i, ‖B i - Y i‖ ≤ r) (i j : Fin 8) :
    |edgeD Y (pdir Y B) i j - (⟪B i, B j⟫ - ⟪Y i, Y j⟫)| ≤ 2 * r ^ 2 := by
  rw [pdir_edgeD]
  have h1 : |⟪B i - Y i, B j - Y j⟫| ≤ r * r :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hr i) (hr j) (norm_nonneg _)
      ((norm_nonneg _).trans (hr i)))
  have h2 := inner_unit_le (hY i) (hY j)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr i)
  have h3 : ‖B i - Y i‖ ^ 2 + ‖B j - Y j‖ ^ 2 ≤ 2 * r ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hr i) 2
    have := pow_le_pow_left₀ (norm_nonneg _) (hr j) 2
    linarith
  have h4 : |⟪Y i, Y j⟫ * (‖B i - Y i‖ ^ 2 + ‖B j - Y j‖ ^ 2) / 2| ≤ r ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖B i - Y i‖ ^ 2 +
      ‖B j - Y j‖ ^ 2), abs_two]
    have := mul_le_mul h2 h3 (by positivity) zero_le_one
    linarith
  have e : ⟪B i, B j⟫ - ⟪Y i, Y j⟫ - ⟪B i - Y i, B j - Y j⟫ +
      ⟪Y i, Y j⟫ * (‖B i - Y i‖ ^ 2 + ‖B j - Y j‖ ^ 2) / 2 - (⟪B i, B j⟫ - ⟪Y i, Y j⟫) =
      -⟪B i - Y i, B j - Y j⟫ + ⟪Y i, Y j⟫ * (‖B i - Y i‖ ^ 2 + ‖B j - Y j‖ ^ 2) / 2 := by ring
  rw [e]
  calc |-⟪B i - Y i, B j - Y j⟫ + ⟪Y i, Y j⟫ * (‖B i - Y i‖ ^ 2 + ‖B j - Y j‖ ^ 2) / 2|
      ≤ |⟪B i - Y i, B j - Y j⟫| + |⟪Y i, Y j⟫ * (‖B i - Y i‖ ^ 2 + ‖B j - Y j‖ ^ 2) / 2| := by
        rw [← abs_neg ⟪B i - Y i, B j - Y j⟫]; exact abs_add_le _ _
    _ ≤ r * r + r ^ 2 := add_le_add h1 h4
    _ = 2 * r ^ 2 := by ring

theorem pdir_norm_le {Y B : Points 8} (hY : ∀ i, ‖Y i‖ = 1) {r : ℝ} (hr2 : r ≤ 2)
    (hr : ∀ i, ‖B i - Y i‖ ≤ r) (i : Fin 8) : ‖pdir Y B i‖ ≤ 2 * r := by
  unfold pdir
  have h0 := norm_nonneg (B i - Y i)
  calc ‖(B i - Y i) + (‖B i - Y i‖ ^ 2 / 2) • Y i‖
      ≤ ‖B i - Y i‖ + ‖(‖B i - Y i‖ ^ 2 / 2) • Y i‖ := norm_add_le _ _
    _ = ‖B i - Y i‖ + ‖B i - Y i‖ ^ 2 / 2 := by
        rw [norm_smul, hY i, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ 2 * r := by nlinarith [hr i]

/-! ## 边上的界 -/

theorem edgeD_bound {Y v : Points 8} (hY : ∀ i, ‖Y i‖ = 1) {s : ℝ} (hv : ∀ i, ‖v i‖ ≤ s)
    (i j : Fin 8) : |edgeD Y v i j| ≤ 2 * s := by
  unfold edgeD
  have h1 : |⟪v i, Y j⟫| ≤ s := by
    have := abs_real_inner_le_norm (v i) (Y j); rw [hY j, mul_one] at this
    exact this.trans (hv i)
  have h2 : |⟪Y i, v j⟫| ≤ s := by
    have := abs_real_inner_le_norm (Y i) (v j); rw [hY i, one_mul] at this
    exact this.trans (hv j)
  calc |⟪v i, Y j⟫ + ⟪Y i, v j⟫| ≤ |⟪v i, Y j⟫| + |⟪Y i, v j⟫| := abs_add_le _ _
    _ ≤ 2 * s := by linarith

theorem edgeD_add (Y u v : Points 8) (i j : Fin 8) :
    edgeD Y (u + v) i j = edgeD Y u i j + edgeD Y v i j := by
  unfold edgeD; simp only [Pi.add_apply, inner_add_left, inner_add_right]; ring

theorem edgeD_sub (Y u v : Points 8) (i j : Fin 8) :
    edgeD Y (u - v) i j = edgeD Y u i j - edgeD Y v i j := by
  unfold edgeD; simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]; ring

theorem edgeD_smul (Y v : Points 8) (a : ℝ) (i j : Fin 8) :
    edgeD Y (a • v) i j = a * edgeD Y v i j := by
  unfold edgeD; simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring

theorem edgeD_sum (Y : Points 8) (a : Fin 8 → ℝ) (u : Fin 8 → Points 8) (i j : Fin 8) :
    edgeD Y (∑ k, a k • u k) i j = ∑ k, a k * edgeD Y (u k) i j := by
  unfold edgeD
  simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem tangent_add {Y u v : Points 8} (hu : Tangent Y u) (hv : Tangent Y v) :
    Tangent Y (u + v) := fun i => by simp [inner_add_right, hu i, hv i]

theorem tangent_sub {Y u v : Points 8} (hu : Tangent Y u) (hv : Tangent Y v) :
    Tangent Y (u - v) := fun i => by simp [inner_sub_right, hu i, hv i]

theorem tangent_sum {Y : Points 8} (a : Fin 8 → ℝ) (u : Fin 8 → Points 8)
    (hu : ∀ k, Tangent Y (u k)) : Tangent Y (∑ k, a k • u k) := fun i => by
  simp only [Finset.sum_apply, Pi.smul_apply, inner_sum, real_inner_smul_right, hu _ i,
    mul_zero, sum_const_zero]

/-! ## 求和 -/

theorem sum_pairs_le {F G : Fin 8 → Fin 8 → ℝ} (h : ∀ i j, i < j → F i j ≤ G i j) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j ≤
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), G i j :=
  sum_le_sum fun i _ => sum_le_sum fun j hj => h i j (mem_filter.mp hj).2

theorem sum_pairs_const (a : ℝ) :
    ∑ i : Fin 8, ∑ _j ∈ univ.filter (fun j => i < j), a = 28 * a := by
  have hc : (∑ i : Fin 8, (univ.filter (fun j => i < j)).card) = 28 := by decide
  simp only [sum_const, nsmul_eq_mul]
  rw [← sum_mul, ← Nat.cast_sum, hc]
  norm_num

theorem sum_nonA_const (a : ℝ) :
    ∑ i : Fin 8, ∑ _j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), a = 20 * a := by
  have hc : (∑ i : Fin 8, (univ.filter (fun j => i < j ∧ ¬ isA i j)).card) = 20 := by decide
  simp only [sum_const, nsmul_eq_mul]
  rw [← sum_mul, ← Nat.cast_sum, hc]
  norm_num

theorem sum_nonA_le {F G : Fin 8 → Fin 8 → ℝ}
    (h : ∀ i j, i < j → ¬ isA i j → F i j ≤ G i j) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), F i j ≤
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), G i j :=
  sum_le_sum fun i _ => sum_le_sum fun j hj => h i j (mem_filter.mp hj).2.1
    (mem_filter.mp hj).2.2

theorem sum_nonA_nonneg {F : Fin 8 → Fin 8 → ℝ} (h : ∀ i j, 0 ≤ F i j) :
    0 ≤ ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), F i j :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => h i j

/-! ## 原势导数与罚项力 -/

section fd
variable {k : ℕ} (w lam : Fin k → ℝ)

/-- 原势导数在 `t ≤ 1` 上的上界。 -/
def Fm : ℝ := ∑ j, w j * lam j * Real.exp (lam j)

theorem fd_bound (hpos : ∀ j, 0 < w j ∧ 0 < lam j) {t : ℝ} (ht : t ≤ 1) :
    0 ≤ fd w lam t ∧ fd w lam t ≤ Fm w lam := by
  unfold fd Fm
  constructor
  · exact sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hpos j).1.le (hpos j).2.le) (Real.exp_pos _).le
  · refine sum_le_sum fun j _ => ?_
    have h1 := hpos j
    have : Real.exp (lam j * t) ≤ Real.exp (lam j) := Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left this (mul_pos h1.1 h1.2).le

end fd

theorem pen_le {c H M t δ : ℝ} (hc : 0 < c) (hH : 0 < H) (ht : t ≤ M - δ) :
    pen c H M t ≤ c * Real.exp (-(H * δ)) := by
  unfold pen
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc.le

theorem pen_symm (c H M : ℝ) (Y : Points 8) (i j : Fin 8) :
    pen c H M ⟪Y i, Y j⟫ = pen c H M ⟪Y j, Y i⟫ := by rw [real_inner_comm]

end Sphere.Work.M545
