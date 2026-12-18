/- Adapted from SphereWork/M537/PsiPos.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Psi

/-!
# M537：编码附近转动下环的严格凸性

取速度 `V_j = κ × W_j`、切向加速度 `A_j = ⟪κ, W_j⟫κ - W_j + ‖V_j‖² W_j`（奇下标，偶下标为零）。
逐对验证 `D² = (edgeD W V)²` 与 `DD = 2⟪V_i, V_j⟫ - G(‖V_i‖² + ‖V_j‖²) + edgeD W A`，
故 `Ψ(W) = secondVar f W V + firstVar f W A`。在编码处 `A` 是切向量，同环边的二阶变化为零，
由 M535 的乘子式与奇方向正曲率得 `Ψ(O) > 0`；再由连续性与单位圆的紧性，在编码附近一致为正。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-- 转动的速度。 -/
def Vel (k1 k2 : ℝ) (W : Points 8) : Points 8 :=
  fun j => if j.val % 2 = 0 then 0 else kx k1 k2 (W j)

/-- 转动的切向加速度。 -/
def Acc (k1 k2 : ℝ) (W : Points 8) : Points 8 :=
  fun j => if j.val % 2 = 0 then 0 else
    (⟪kv k1 k2, W j⟫ • kv k1 k2 - W j) + ⟪kx k1 k2 (W j), kx k1 k2 (W j)⟫ • W j

section ident
variable {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1)

include hk

theorem inner_kx_kx2 (u w : E) :
    ⟪kx k1 k2 u, kx k1 k2 w⟫ = ⟪u, w⟫ - ⟪kv k1 k2, u⟫ * ⟪kv k1 k2, w⟫ := by
  rw [ip, ip, ip, ip]
  simp only [kx, kv, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * hk

omit hk in
/-- 一阶变化的平方。 -/
theorem Dk_sq (W : Points 8) (i j : Fin 8) :
    Dk k1 k2 W i j ^ 2 = edgeD W (Vel k1 k2 W) i j ^ 2 := by
  unfold Dk edgeD Vel
  rcases parity i with hi | hi <;> rcases parity j with hj | hj
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj, real_inner_comm]
  · have h := inner_kx_left (k1 := k1) (k2 := k2) (W i) (W j)
    simp [hi, hj, h]

/-- 二阶变化。 -/
theorem DDk_eq (W : Points 8) (i j : Fin 8) :
    DDk k1 k2 W i j = 2 * ⟪Vel k1 k2 W i, Vel k1 k2 W j⟫ -
      ⟪W i, W j⟫ * (‖Vel k1 k2 W i‖ ^ 2 + ‖Vel k1 k2 W j‖ ^ 2) + edgeD W (Acc k1 k2 W) i j := by
  have hkk := inner_kx_kx2 hk (W i) (W j)
  unfold DDk edgeD Vel Acc
  rcases parity i with hi | hi <;> rcases parity j with hj | hj
  · simp [hi, hj]
  · simp only [hi, hj, zero_ne_one, ite_false, ite_true, inner_zero_left,
      norm_zero, one_ne_zero]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      ← real_inner_self_eq_norm_sq, real_inner_comm (W i) (kv k1 k2)]
    ring
  · simp only [hi, hj, one_ne_zero, ite_false, ite_true, inner_zero_right, norm_zero]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      ← real_inner_self_eq_norm_sq, real_inner_comm (W j) (kv k1 k2), real_inner_comm (W j) (W i)]
    ring
  · simp only [hi, hj, one_ne_zero, ite_false, ite_true]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, ← real_inner_self_eq_norm_sq, hkk,
      real_inner_comm (W i) (kv k1 k2), real_inner_comm (W j) (kv k1 k2),
      real_inner_comm (W j) (W i)]
    ring

end ident

/-- `Ψ` 写成二阶变分加上切向加速度的一阶变分。 -/
theorem Psi_split {f : ℝ → ℝ} {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) (W : Points 8) :
    Psi f k1 k2 W = secondVar f W (Vel k1 k2 W) + firstVar f W (Acc k1 k2 W) := by
  rw [Psi_eq]
  unfold secondVar firstVar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Dk_sq, DDk_eq hk]
  ring

/-! ## 编码的半转对称 -/

theorem optEight_hz (i : Fin 8) : optEight (i + 4) = hz (optEight i) := by
  rw [optEight_ring8]
  fin_cases i <;> simp [ring8, hz, xyz_apply0, xyz_apply1, xyz_apply2]

theorem halfTurn_ez (y : E) : halfTurn (xyz 0 0 1) y = hz y := by
  have h : ⟪y, xyz 0 0 1⟫ = y 2 := by rw [ip]; simp [xyz_apply0, xyz_apply1, xyz_apply2]
  unfold halfTurn hz
  rw [h]
  ext i
  fin_cases i
  · simp [xyz]
  · simp [xyz]
  · simp [xyz]; ring

theorem kx_hz {k1 k2 : ℝ} (x : E) : kx k1 k2 (hz x) = -(hz (kx k1 k2 x)) := by
  unfold kx hz
  ext i
  fin_cases i
  · simp [xyz]
  · simp [xyz]
  · simp [xyz]; ring

/-! ## 编码处为正 -/

theorem inner_self_kx {k1 k2 : ℝ} (x : E) : ⟪x, kx k1 k2 x⟫ = 0 := by
  rw [ip]; simp only [kx, xyz_apply0, xyz_apply1, xyz_apply2]; ring

theorem halfTurn_zero (u : E) : halfTurn u 0 = 0 := by simp [halfTurn]

theorem par2 (i : Fin 8) : (i + 2).val % 2 = i.val % 2 := by revert i; decide
theorem par4 (i : Fin 8) : (i + 4).val % 2 = i.val % 2 := by revert i; decide

theorem O1_comb : optEight 1 = (-(1 / 2) : ℝ) • optEight 0 + cq • optEight 2 -
    (cq + 1 / 2) • optEight 4 := by
  rw [optEight_ring8, ring8_0, ring8_1, ring8_2, ring8_4, xyz_smul, xyz_smul, xyz_smul, xyz_add,
    xyz_sub]
  exact xyz_ext (by ring) (by ring) (by ring)

section code
variable {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1)
include hk

omit hk in
theorem Vel_tangent_O : Tangent optEight (Vel k1 k2 optEight) := by
  intro j
  unfold Vel
  split_ifs
  · simp
  · exact inner_self_kx _

theorem Acc_tangent_O : Tangent optEight (Acc k1 k2 optEight) := by
  intro j
  unfold Acc
  split_ifs
  · simp
  · rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      inner_kx_kx2 hk, real_inner_self_eq_norm_sq, optEight_norm j, real_inner_comm (kv k1 k2)]
    ring

omit hk in
theorem Vel_A_O (i : Fin 8) : edgeD optEight (Vel k1 k2 optEight) i (i + 2) = 0 := by
  have h := Dk_sq (k1 := k1) (k2 := k2) optEight i (i + 2)
  have h0 : Dk k1 k2 optEight i (i + 2) = 0 := by
    unfold Dk
    rcases parity i with hi | hi <;> simp [hi, par2 i]
  rw [h0] at h
  have h2 : edgeD optEight (Vel k1 k2 optEight) i (i + 2) ^ 2 = 0 := by rw [← h]; ring
  exact pow_eq_zero_iff two_ne_zero |>.mp h2

omit hk in
theorem Vel_odd_O (i : Fin 8) :
    Vel k1 k2 optEight (i + 4) = -(halfTurn (xyz 0 0 1) (Vel k1 k2 optEight i)) := by
  unfold Vel
  rw [par4 i]
  split_ifs
  · rw [halfTurn_zero, neg_zero]
  · rw [optEight_hz, kx_hz, halfTurn_ez]

theorem Vel_not_rot_O : ¬ Rotational optEight (Vel k1 k2 optEight) := by
  rintro ⟨A, -, hA⟩
  have h0 : A (optEight 0) = 0 := by rw [← hA 0]; simp [Vel]
  have h2 : A (optEight 2) = 0 := by rw [← hA 2]; simp [Vel]
  have h4 : A (optEight 4) = 0 := by rw [← hA 4]; simp [Vel]
  have h1 : A (optEight 1) = 0 := by
    rw [O1_comb, map_sub, map_add, map_smul, map_smul, map_smul, h0, h2, h4]; simp
  have hv : Vel k1 k2 optEight 1 = kx k1 k2 (optEight 1) := by simp [Vel]
  rw [← hA 1, hv] at h1
  have hz := zq_pos
  have c0 := congrArg (fun v : E => v 0) h1
  have c1 := congrArg (fun v : E => v 1) h1
  rw [optEight_ring8, ring8_1] at c0 c1
  simp [kx, xyz] at c0 c1
  rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1
  · rw [c0, c1] at hk; norm_num at hk
  · exact absurd c1 hz.ne'
  · exact absurd c0 hz.ne'
  · exact absurd c0 hz.ne'

end code

section pos
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hM535 : M535) (hM519 : M519)
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j) (hk0 : 0 < k)
include hM535 hM519 hf hpos hk0

/-- 编码处 `Ψ > 0`。 -/
theorem Psi_O_pos {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) : 0 < Psi f k1 k2 optEight := by
  have hodd := oddCurv_code hM535 hM519 hf hpos hk0 (Vel k1 k2 optEight) Vel_tangent_O
    (Vel_not_rot_O hk) Vel_A_O Vel_odd_O
  rw [Psi_split hk, firstVar_code hM535 hM519 hf hpos _ (Acc_tangent_O hk)]
  have hA : ∀ i, edgeD optEight (Acc k1 k2 optEight) i (i + 2) =
      codeQ * (‖Vel k1 k2 optEight i‖ ^ 2 + ‖Vel k1 k2 optEight (i + 2)‖ ^ 2) -
        2 * ⟪Vel k1 k2 optEight i, Vel k1 k2 optEight (i + 2)⟫ := by
    intro i
    have h := DDk_eq hk optEight i (i + 2)
    have h0 : DDk k1 k2 optEight i (i + 2) = 0 := by simp [DDk, par2 i]
    have hq : ⟪optEight i, optEight (i + 2)⟫ = codeQ := by
      obtain ⟨hzz, -, hz, hc⟩ := code_facts
      rw [optEight_ring8, ip_ring8 hz hz hz hz hc]
      fin_cases i <;> simp [tab, hzz]
    rw [h0, hq] at h
    linarith
  simp_rw [hA]
  have : -betaF w lam * ∑ i, (codeQ * (‖Vel k1 k2 optEight i‖ ^ 2 +
      ‖Vel k1 k2 optEight (i + 2)‖ ^ 2) - 2 * ⟪Vel k1 k2 optEight i, Vel k1 k2 optEight (i + 2)⟫) =
      betaF w lam * ∑ i, (2 * ⟪Vel k1 k2 optEight i, Vel k1 k2 optEight (i + 2)⟫ -
        codeQ * (‖Vel k1 k2 optEight i‖ ^ 2 + ‖Vel k1 k2 optEight (i + 2)‖ ^ 2)) := by
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact hodd

end pos

end Sphere.Proofs.M549Work
