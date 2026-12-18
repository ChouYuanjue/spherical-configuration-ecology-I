/- Adapted from SphereWork/M537/Tilt.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Odd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# M537：把下环的对称轴转正

记下环 `S = P_1 + P_5`、`n = -S/‖S‖`。取水平轴 `κ ∝ (n₁, -n₀, 0)`（`n` 竖直时取 `(1, 0, 0)`）
及 `φ = arccos n₂`，则 `rot_φ n = e_z`。只转下环得到 `Y`，它的 `Y_1 + Y_5 = (0, 0, -‖S‖)`。
单位向量绕单位轴转 `α` 后移动至多 `|α|`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 转角的移动量 -/

theorem rotH_dist {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) (α : ℝ) {x : E} (hx : ‖x‖ = 1) :
    ‖rotH k1 k2 α x - x‖ ≤ |α| := by
  have h1 : ‖rotH k1 k2 α x - x‖ ^ 2 = 2 - 2 * ⟪x, rotH k1 k2 α x⟫ := by
    rw [norm_sub_sq_real, rotH_norm hk, hx, real_inner_comm]; ring
  have h2 : ⟪x, rotH k1 k2 α x⟫ = Real.cos α * (1 - ⟪kv k1 k2, x⟫ ^ 2) + ⟪kv k1 k2, x⟫ ^ 2 := by
    rw [inner_rotH]
    have : ⟪x, kx k1 k2 x⟫ = 0 := by
      rw [ip]; simp only [kx, xyz_apply0, xyz_apply1, xyz_apply2]; ring
    rw [this, real_inner_self_eq_norm_sq, hx]; ring
  have hkx : ⟪kv k1 k2, x⟫ ^ 2 ≤ 1 := by
    have := real_inner_mul_inner_self_le (kv k1 k2) x
    have hkv : ⟪kv k1 k2, kv k1 k2⟫ = 1 := by
      unfold kv; rw [inner_xyz]; nlinarith
    rw [hkv, real_inner_self_eq_norm_sq, hx] at this
    nlinarith [real_inner_comm x (kv k1 k2)]
  have hc := Real.one_sub_sq_div_two_le_cos (x := α)
  have h3 : ‖rotH k1 k2 α x - x‖ ^ 2 ≤ α ^ 2 := by
    rw [h1, h2]
    have : 0 ≤ 1 - ⟪kv k1 k2, x⟫ ^ 2 := by linarith
    nlinarith [sq_nonneg α]
  have h4 := Real.sqrt_le_sqrt h3
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h4

/-! ## 转轴与转角 -/

/-- 下环的和。 -/
def oddSum (P : Points 8) : E := P 1 + P 5

/-- 下环的对称轴方向（朝上）。 -/
def nvec (P : Points 8) : E := -(‖oddSum P‖⁻¹ • oddSum P)

def rho (P : Points 8) : ℝ := Real.sqrt (nvec P 0 ^ 2 + nvec P 1 ^ 2)

def k1 (P : Points 8) : ℝ := if rho P = 0 then 1 else nvec P 1 / rho P
def k2 (P : Points 8) : ℝ := if rho P = 0 then 0 else -(nvec P 0) / rho P

def phi (P : Points 8) : ℝ := Real.arccos (nvec P 2)

/-- 只转下环。 -/
def tilt (P : Points 8) (α : ℝ) : Points 8 :=
  fun j => if j.val % 2 = 0 then P j else rotH (k1 P) (k2 P) α (P j)

theorem k_sq (P : Points 8) : k1 P ^ 2 + k2 P ^ 2 = 1 := by
  unfold k1 k2
  split_ifs with h
  · norm_num
  · have hp : 0 < rho P := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    have hr : rho P ^ 2 = nvec P 0 ^ 2 + nvec P 1 ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    linarith

section align
variable {P : Points 8} (hS : oddSum P ≠ 0)
include hS

theorem nvec_norm : ‖nvec P‖ = 1 := by
  unfold nvec; rw [norm_neg]; exact unit_of_ne hS

theorem nvec_coords : nvec P 0 ^ 2 + nvec P 1 ^ 2 + nvec P 2 ^ 2 = 1 := by
  have h := ip_self (nvec P)
  rw [real_inner_self_eq_norm_sq, nvec_norm hS] at h
  linarith

theorem rotH_nvec : rotH (k1 P) (k2 P) (phi P) (nvec P) = xyz 0 0 1 := by
  have hc := nvec_coords hS
  have hn2 : -1 ≤ nvec P 2 ∧ nvec P 2 ≤ 1 := by constructor <;> nlinarith
  have hcos : Real.cos (phi P) = nvec P 2 := Real.cos_arccos hn2.1 hn2.2
  have hsin : Real.sin (phi P) = rho P := by
    unfold phi rho
    rw [Real.sin_arccos]
    congr 1
    linarith
  rw [xyz_eta (nvec P)]
  simp only [rotH, xyz_apply0, xyz_apply1, xyz_apply2, hcos, hsin]
  unfold k1 k2
  split_ifs with h
  · -- `n` 竖直
    have h0 : nvec P 0 ^ 2 + nvec P 1 ^ 2 = 0 := by
      unfold rho at h; exact (Real.sqrt_eq_zero (by positivity)).mp h
    have e0 : nvec P 0 = 0 := by nlinarith
    have e1 : nvec P 1 = 0 := by nlinarith
    have e2 : nvec P 2 ^ 2 = 1 := by linarith
    rw [e0, e1, h]
    refine xyz_ext (by ring) (by ring) ?_
    simp only [mul_zero, sub_zero, add_zero]
    nlinarith [hn2.1, hn2.2]
  · have hp : 0 < rho P := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    have hr : rho P ^ 2 = nvec P 0 ^ 2 + nvec P 1 ^ 2 := Real.sq_sqrt (by positivity)
    refine xyz_ext ?_ ?_ ?_
    · field_simp; ring
    · field_simp; ring
    · field_simp; nlinarith

theorem oddSum_eq : oddSum P = (-‖oddSum P‖) • nvec P := by
  unfold nvec
  rw [smul_neg, smul_smul, neg_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hS), neg_smul,
    one_smul, neg_neg]

/-- 转正后的下环和是竖直的。 -/
theorem tilt_sum : tilt P (phi P) 1 + tilt P (phi P) 5 = xyz 0 0 (-‖oddSum P‖) := by
  simp only [tilt, show (1 : Fin 8).val % 2 = 1 from rfl, show (5 : Fin 8).val % 2 = 1 from rfl]
  simp only [one_ne_zero, ite_false]
  rw [← rotH_add]
  have hsum : P 1 + P 5 = (-‖oddSum P‖) • nvec P := oddSum_eq hS
  rw [hsum, rotH_smul, rotH_nvec hS, xyz_smul]
  exact xyz_ext (by ring) (by ring) (by ring)

end align

/-! ## 转动保持的量 -/

section keep
variable {M : ℝ} {P : Points 8}

theorem tilt_even (α : ℝ) {j : Fin 8} (hj : j.val % 2 = 0) : tilt P α j = P j := by
  simp [tilt, hj]

theorem tilt_odd (α : ℝ) {j : Fin 8} (hj : j.val % 2 = 1) :
    tilt P α j = rotH (k1 P) (k2 P) α (P j) := by
  simp [tilt, hj]

theorem tilt_norm (hP : ∀ j, ‖P j‖ = 1) (α : ℝ) (j : Fin 8) : ‖tilt P α j‖ = 1 := by
  unfold tilt
  split_ifs
  · exact hP j
  · rw [rotH_norm (k_sq P), hP j]

theorem tilt_A (hA : ∀ i, ⟪P i, P (i + 2)⟫ = M) (α : ℝ) (i : Fin 8) :
    ⟪tilt P α i, tilt P α (i + 2)⟫ = M := by
  have hpar : (i + 2).val % 2 = i.val % 2 := by
    revert i; decide
  unfold tilt
  rw [hpar]
  split_ifs
  · exact hA i
  · rw [rotH_inner (k_sq P)]; exact hA i

theorem tilt_zero : tilt P 0 = P := by
  funext j
  unfold tilt
  split_ifs
  · rfl
  · exact rotH_zero _

theorem tilt_dist (hP : ∀ j, ‖P j‖ = 1) (α : ℝ) (j : Fin 8) : ‖tilt P α j - P j‖ ≤ |α| := by
  unfold tilt
  split_ifs
  · simp
  · exact rotH_dist (k_sq P) α (hP j)

end keep

end Sphere.Proofs.M549Work
