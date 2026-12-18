import SphereWork.M545.Smooth

/-!
# M545：切向梯度与近似对偶方向

记 `L = E_f + β_f ∑ G_{k,k+2}`。对单位点组和切向量，`dL(Y) v = ∑_i ⟪v_i, T_i(Y)⟫`，其中
`T_i(Y)` 是欧氏梯度在 `Y_i` 切平面上的投影。由 M535，编码处 `T = 0`；`T` 光滑，故在编码附近
`‖T_i(Y)‖ ≤ K dist(Y, 编码)`。另取八个切向场 `ud k`：在编码处其步距二行恰为单位矩阵，
其余处与单位矩阵相差 `O(dist(Y, 编码))`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-! ## 切向梯度 -/

section grad
variable {k : ℕ} (w lam : Fin k → ℝ) (β : ℝ)

/-- 原势导数的光滑代表。 -/
def fd (t : ℝ) : ℝ := ∑ j, w j * lam j * Real.exp (lam j * t)

/-- 拉格朗日函数的欧氏梯度。 -/
def Gr (Y : Points 8) (i : Fin 8) : E :=
  ∑ j ∈ univ.filter (fun j => j ≠ i), fd w lam ⟪Y i, Y j⟫ • Y j + β • (Y (i + 2) + Y (i + 6))

/-- 切向梯度。 -/
def Tg (Y : Points 8) : Points 8 := fun i => Gr w lam β Y i - ⟪Gr w lam β Y i, Y i⟫ • Y i

theorem Tg_contDiff : ContDiff ℝ 1 (Tg w lam β) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold Tg Gr fd
  fun_prop

end grad

section dl
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)

include hf in
/-- `dL(Y) v` 的切向梯度形式。 -/
theorem dL_eq (β : ℝ) {Y : Points 8} (hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1)
    (v : Points 8) (hv : Tangent Y v) :
    firstVar f Y v + β * ∑ m, edgeD Y v m (m + 2) = ∑ i, ⟪v i, Tg w lam β Y i⟫ := by
  have e1 : firstVar f Y v =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), fd w lam ⟪Y i, Y j⟫ * edgeD Y v i j := by
    unfold firstVar
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [deriv_f hf (hY1 i j (mem_filter.mp hj).2)]
    rfl
  rw [e1, fsum_grad, sumA_grad, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have ht : ⟪v i, Y i⟫ = 0 := by rw [real_inner_comm]; exact hv i
  unfold Tg Gr
  rw [inner_sub_right, real_inner_smul_right, ht, mul_zero, sub_zero]
  simp only [inner_add_right, real_inner_smul_right]

end dl

section code
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hM535 : M535) (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j)
include hM535 hf hpos

/-- 编码处切向梯度为零。 -/
theorem Tg_O : Tg w lam (betaF w lam) optEight = 0 := by
  set T := Tg w lam (betaF w lam) optEight with hT
  have htan : Tangent optEight T := by
    intro i
    rw [hT]
    unfold Tg
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, optEight_norm,
      real_inner_comm]
    ring
  have h := dL_eq hf (betaF w lam) optEight_inner_lt T htan
  rw [firstVar_code hM535 hf hpos T htan] at h
  have h0 : ∑ i, ⟪T i, T i⟫ = 0 := by linarith
  have hnn : ∀ i ∈ (univ : Finset (Fin 8)), 0 ≤ ⟪T i, T i⟫ :=
    fun i _ => real_inner_self_nonneg
  funext i
  have := (sum_eq_zero_iff_of_nonneg hnn).mp h0 i (mem_univ i)
  exact inner_self_eq_zero.mp this

/-- 编码附近切向梯度的线性界。 -/
theorem Tg_lip : ∃ K ρ : ℝ, 0 ≤ K ∧ 0 < ρ ∧ ∀ Y : Points 8, dist Y optEight < ρ →
    ∀ i, ‖Tg w lam (betaF w lam) Y i‖ ≤ K * dist Y optEight := by
  obtain ⟨K, t, ht, hlip⟩ := (Tg_contDiff w lam (betaF w lam)).contDiffAt.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨K, ρ, K.2, hρ, fun Y hY i => ?_⟩
  have h1 := hlip.dist_le_mul Y (hball hY) optEight (hball (Metric.mem_ball_self hρ))
  rw [Tg_O hM535 hf hpos, dist_zero_right] at h1
  exact (norm_le_pi_norm (Tg w lam (betaF w lam) Y) i).trans h1

end code

/-! ## 近似对偶方向 -/

/-- 第零条步距二边的对偶系数。 -/
def a1 : Fin 8 → ℝ :=
  ![0, 0, 1 / (2 * zq), 0, -(1 / (4 * zq)), 0, 1 / (4 * zq), 0]
def b1 : Fin 8 → ℝ := ![0, 0, -(1 / 2), 0, -(1 / 4), 0, -(1 / 4), 0]

def kap : ℝ := 1 / (1 - zq ^ 2)

/-- 第 `k` 条步距二边的近似对偶方向。 -/
def ud (k : Fin 8) (Y : Points 8) : Points 8 :=
  wit Y (fun j => kap * (sg k * a1 (j - k))) (fun j => kap * b1 (j - k))

theorem zq_sq : zq ^ 2 = codeQ := by unfold zq; exact sq_sqrt_q

theorem one_sub_zq_sq : 1 - zq ^ 2 ≠ 0 := by
  rw [zq_sq]; linarith [q_bounds.2]

theorem row_phi (m : Fin 8) :
    sg m * zq * (a1 m + a1 (m + 2)) + (b1 m - b1 (m + 2)) = if m = 0 then 1 else 0 := by
  have hz : zq ≠ 0 := zq_pos.ne'
  fin_cases m <;> simp [a1, b1, sg] <;> field_simp <;> ring

/-- 编码处对偶方向的步距二行。 -/
theorem ud_rows_O (k j : Fin 8) :
    edgeD optEight (ud k optEight) j (j + 2) = if j = k then 1 else 0 := by
  rw [optEight_ring8]
  have h := rowA (z := zq) (c := cq) Rzq_sq (fun j => kap * (sg k * a1 (j - k)))
    (fun j => kap * b1 (j - k)) cq_sq j
  unfold ud
  rw [show ring8 zq zq zq zq cq cq = Y0 zq cq from rfl, h]
  have e1 : j + 2 - k = j - k + 2 := by abel
  rw [e1]
  have e2 : sg j * zq * (kap * (sg k * a1 (j - k)) + kap * (sg k * a1 (j - k + 2))) +
      (kap * b1 (j - k) - kap * b1 (j - k + 2)) =
      kap * (sg j * sg k * zq * (a1 (j - k) + a1 (j - k + 2)) + (b1 (j - k) - b1 (j - k + 2))) := by
    ring
  rw [e2, sg_mul_sub, row_phi]
  by_cases hjk : j = k
  · subst hjk; simp [kap, one_sub_zq_sq]
  · have : j - k ≠ 0 := sub_ne_zero.mpr hjk
    simp [this, hjk]

theorem ud_tangent {Y : Points 8} (hY : ∀ j, ‖Y j‖ = 1) (k : Fin 8) : Tangent Y (ud k Y) :=
  wit_tangent hY _ _

theorem ud_contDiff : ContDiff ℝ 1 (fun Y : Points 8 => fun p : Fin 8 × Fin 8 =>
    edgeD Y (ud p.2 Y) p.1 (p.1 + 2)) := by
  refine contDiff_pi.mpr fun p => ?_
  unfold edgeD ud wit Zv Fv
  fun_prop

theorem ud_cont (k : Fin 8) : Continuous (ud k) := by
  have : ContDiff ℝ 1 (ud k) := by
    refine contDiff_pi.mpr fun j => ?_
    unfold ud wit Zv Fv
    fun_prop
  exact this.continuous

/-- 对偶方向在编码附近的界。 -/
theorem ud_near : ∃ K' Cu ρ : ℝ, 0 ≤ K' ∧ 0 ≤ Cu ∧ 0 < ρ ∧ ∀ Y : Points 8,
    dist Y optEight < ρ → (∀ k j, |edgeD Y (ud k Y) j (j + 2) - (if j = k then 1 else 0)| ≤
      K' * dist Y optEight) ∧ ∀ k, ‖ud k Y‖ ≤ Cu := by
  obtain ⟨K, t, ht, hlip⟩ := ud_contDiff.contDiffAt (x := optEight).exists_lipschitzOnWith
  obtain ⟨ρ1, hρ1, hball⟩ := Metric.mem_nhds_iff.mp ht
  have hc : ContinuousAt (fun Y : Points 8 => fun k => ud k Y) optEight :=
    (continuous_pi fun k => ud_cont k).continuousAt
  obtain ⟨ρ2, hρ2, hb2⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  refine ⟨K, ‖fun k => ud k optEight‖ + 1, min ρ1 ρ2, K.2, by positivity, lt_min hρ1 hρ2,
    fun Y hY => ⟨fun k j => ?_, fun k => ?_⟩⟩
  · have hY1 : Y ∈ t := hball (lt_of_lt_of_le hY (min_le_left _ _))
    have h1 := hlip.dist_le_mul Y hY1 optEight (hball (Metric.mem_ball_self hρ1))
    have h2 := dist_le_pi_dist (fun p : Fin 8 × Fin 8 => edgeD Y (ud p.2 Y) p.1 (p.1 + 2))
      (fun p : Fin 8 × Fin 8 => edgeD optEight (ud p.2 optEight) p.1 (p.1 + 2)) (j, k)
    simp only at h2
    rw [ud_rows_O, Real.dist_eq] at h2
    exact h2.trans h1
  · have h1 := hb2 (lt_of_lt_of_le hY (min_le_right _ _))
    have h2 : ‖ud k Y - ud k optEight‖ ≤ 1 := by
      have := dist_le_pi_dist (fun k => ud k Y) (fun k => ud k optEight) k
      rw [dist_eq_norm] at this
      exact this.trans h1.le
    have h3 := norm_le_pi_norm (fun k => ud k optEight) k
    calc ‖ud k Y‖ ≤ ‖ud k Y - ud k optEight‖ + ‖ud k optEight‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖fun k => ud k optEight‖ := add_le_add h2 h3
      _ = ‖fun k => ud k optEight‖ + 1 := by ring

end Sphere.Work.M545
