/- Adapted from SphereWork/M537/Rot.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Frame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# M537：绕水平轴的旋转

对水平单位轴 `κ = (k₁, k₂, 0)` 用 Rodrigues 公式
`rot_α x = cos α · x + sin α · (κ × x) + (1 - cos α)⟪κ, x⟫ κ`。它保持内积、线性、
以 `-α` 为逆，与竖轴半转共轭后转角变号，并固定 `κ`。对固定向量 `p`，
`⟪p, rot_α y⟫ = cos α (⟪p, y⟫ - ⟪κ, p⟫⟪κ, y⟫) + sin α ⟪p, κ × y⟫ + ⟪κ, p⟫⟪κ, y⟫`，
其导数为 `⟪p, κ × rot_α y⟫`，二阶导数为 `⟪κ, p⟫⟪κ, y⟫ - ⟪p, rot_α y⟫`。
对单位向量 `n` 取 `κ ∝ (n₁, -n₀, 0)`、`α = arccos n₂`，则 `rot_α n = e_z`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 定义 -/

/-- 绕水平单位轴 `(k₁, k₂, 0)` 转角 `α`。 -/
def rotH (k1 k2 α : ℝ) (x : E) : E :=
  xyz (Real.cos α * x 0 + Real.sin α * (k2 * x 2) + (1 - Real.cos α) * (k1 * x 0 + k2 * x 1) * k1)
    (Real.cos α * x 1 - Real.sin α * (k1 * x 2) + (1 - Real.cos α) * (k1 * x 0 + k2 * x 1) * k2)
    (Real.cos α * x 2 + Real.sin α * (k1 * x 1 - k2 * x 0))

/-- `(k₁, k₂, 0) × x`。 -/
def kx (k1 k2 : ℝ) (x : E) : E := xyz (k2 * x 2) (-(k1 * x 2)) (k1 * x 1 - k2 * x 0)

/-- 水平轴向量。 -/
def kv (k1 k2 : ℝ) : E := xyz k1 k2 0

/-- 竖轴半转。 -/
def hz (x : E) : E := xyz (-(x 0)) (-(x 1)) (x 2)

section props
variable {k1 k2 : ℝ}

theorem rotH_coords (α : ℝ) (x : E) :
    rotH k1 k2 α x 0 = Real.cos α * x 0 + Real.sin α * (k2 * x 2) +
      (1 - Real.cos α) * (k1 * x 0 + k2 * x 1) * k1 ∧
    rotH k1 k2 α x 1 = Real.cos α * x 1 - Real.sin α * (k1 * x 2) +
      (1 - Real.cos α) * (k1 * x 0 + k2 * x 1) * k2 ∧
    rotH k1 k2 α x 2 = Real.cos α * x 2 + Real.sin α * (k1 * x 1 - k2 * x 0) :=
  ⟨rfl, rfl, rfl⟩

theorem rotH_zero (x : E) : rotH k1 k2 0 x = x := by
  rw [xyz_eta x]
  simp [rotH, xyz_apply0, xyz_apply1, xyz_apply2]

theorem rotH_add (α : ℝ) (x y : E) : rotH k1 k2 α (x + y) = rotH k1 k2 α x + rotH k1 k2 α y := by
  ext i; fin_cases i <;> simp [rotH, xyz] <;> ring

theorem rotH_smul (α r : ℝ) (x : E) : rotH k1 k2 α (r • x) = r • rotH k1 k2 α x := by
  ext i; fin_cases i <;> simp [rotH, xyz] <;> ring

theorem rotH_sub (α : ℝ) (x y : E) : rotH k1 k2 α (x - y) = rotH k1 k2 α x - rotH k1 k2 α y := by
  ext i; fin_cases i <;> simp [rotH, xyz] <;> ring

variable (hk : k1 ^ 2 + k2 ^ 2 = 1)
include hk

theorem rotH_inner (α : ℝ) (x y : E) : ⟪rotH k1 k2 α x, rotH k1 k2 α y⟫ = ⟪x, y⟫ := by
  have hcs := Real.cos_sq_add_sin_sq α
  rw [ip, ip]
  simp only [rotH, xyz_apply0, xyz_apply1, xyz_apply2]
  set C := Real.cos α; set S := Real.sin α
  linear_combination
    (k1 ^ 4 * x 0 * y 0 + k1 ^ 3 * k2 * x 0 * y 1 + k1 ^ 3 * k2 * x 1 * y 0 +
      k1 ^ 2 * k2 ^ 2 * x 0 * y 0 + k1 ^ 2 * k2 ^ 2 * x 1 * y 1 - 2 * k1 ^ 2 * x 0 * y 0 +
      k1 * k2 ^ 3 * x 0 * y 1 + k1 * k2 ^ 3 * x 1 * y 0 - 2 * k1 * k2 * x 0 * y 1 -
      2 * k1 * k2 * x 1 * y 0 + k2 ^ 4 * x 1 * y 1 - 2 * k2 ^ 2 * x 1 * y 1 + x 0 * y 0 +
      x 1 * y 1 + x 2 * y 2) * hcs +
    (-2 * C * k1 ^ 2 * x 0 * y 0 - 2 * C * k1 * k2 * x 0 * y 1 - 2 * C * k1 * k2 * x 1 * y 0 -
      2 * C * k2 ^ 2 * x 1 * y 1 - S ^ 2 * k1 ^ 2 * x 0 * y 0 - S ^ 2 * k1 * k2 * x 0 * y 1 -
      S ^ 2 * k1 * k2 * x 1 * y 0 - S ^ 2 * k2 ^ 2 * x 1 * y 1 + S ^ 2 * x 0 * y 0 +
      S ^ 2 * x 1 * y 1 + S ^ 2 * x 2 * y 2 + 2 * k1 ^ 2 * x 0 * y 0 + 2 * k1 * k2 * x 0 * y 1 +
      2 * k1 * k2 * x 1 * y 0 + 2 * k2 ^ 2 * x 1 * y 1) * hk

theorem rotH_norm (α : ℝ) (x : E) : ‖rotH k1 k2 α x‖ = ‖x‖ :=
  norm_of_sq (rotH_inner hk α x x)

theorem rotH_inv (α : ℝ) (x : E) : rotH k1 k2 (-α) (rotH k1 k2 α x) = x := by
  have hcs := Real.cos_sq_add_sin_sq α
  rw [xyz_eta x]
  simp only [rotH, xyz_apply0, xyz_apply1, xyz_apply2, Real.cos_neg, Real.sin_neg]
  set C := Real.cos α; set S := Real.sin α
  refine xyz_ext ?_ ?_ ?_
  · linear_combination
      (k1 ^ 4 * x 0 + k1 ^ 3 * k2 * x 1 + k1 ^ 2 * k2 ^ 2 * x 0 - 2 * k1 ^ 2 * x 0 +
        k1 * k2 ^ 3 * x 1 - 2 * k1 * k2 * x 1 + x 0) * hcs +
      (-2 * C * k1 ^ 2 * x 0 - 2 * C * k1 * k2 * x 1 - S ^ 2 * k1 ^ 2 * x 0 -
        S ^ 2 * k1 * k2 * x 1 + S ^ 2 * x 0 + 2 * k1 ^ 2 * x 0 + 2 * k1 * k2 * x 1) * hk
  · linear_combination
      (k1 ^ 3 * k2 * x 0 + k1 ^ 2 * k2 ^ 2 * x 1 + k1 * k2 ^ 3 * x 0 - 2 * k1 * k2 * x 0 +
        k2 ^ 4 * x 1 - 2 * k2 ^ 2 * x 1 + x 1) * hcs +
      (-2 * C * k1 * k2 * x 0 - 2 * C * k2 ^ 2 * x 1 - S ^ 2 * k1 * k2 * x 0 -
        S ^ 2 * k2 ^ 2 * x 1 + S ^ 2 * x 1 + 2 * k1 * k2 * x 0 + 2 * k2 ^ 2 * x 1) * hk
  · linear_combination (x 2) * hcs + (S ^ 2 * x 2) * hk

theorem inner_kx_kx (p x : E) :
    ⟪p, kx k1 k2 (kx k1 k2 x)⟫ = ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, x⟫ - ⟪p, x⟫ := by
  rw [ip, ip, ip, ip]
  simp only [kx, kv, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (-(p 0 * x 0 + p 1 * x 1 + p 2 * x 2)) * hk

end props

/-! ## 半转共轭与内积的三角形式 -/

section trig
variable {k1 k2 : ℝ}

theorem hz_rotH_hz (α : ℝ) (x : E) : hz (rotH k1 k2 α (hz x)) = rotH k1 k2 (-α) x := by
  rw [xyz_eta x]
  simp only [hz, rotH, xyz_apply0, xyz_apply1, xyz_apply2, Real.cos_neg, Real.sin_neg]
  refine xyz_ext ?_ ?_ ?_ <;> ring

theorem inner_kx_left (x y : E) : ⟪kx k1 k2 x, y⟫ = -⟪x, kx k1 k2 y⟫ := by
  rw [ip, ip]; simp only [kx, xyz_apply0, xyz_apply1, xyz_apply2]; ring

/-- 内积的三角形式。 -/
theorem inner_rotH (α : ℝ) (p y : E) : ⟪p, rotH k1 k2 α y⟫ =
    Real.cos α * (⟪p, y⟫ - ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫) + Real.sin α * ⟪p, kx k1 k2 y⟫ +
      ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫ := by
  rw [ip, ip, ip, ip, ip]
  simp only [rotH, kx, kv, xyz_apply0, xyz_apply1, xyz_apply2]
  ring

variable (hk : k1 ^ 2 + k2 ^ 2 = 1)
include hk

theorem inner_kx_rotH (α : ℝ) (p y : E) : ⟪p, kx k1 k2 (rotH k1 k2 α y)⟫ =
    Real.cos α * ⟪p, kx k1 k2 y⟫ - Real.sin α * (⟪p, y⟫ - ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫) := by
  rw [ip, ip, ip, ip, ip]
  simp only [rotH, kx, kv, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (-(Real.sin α) * (p 0 * y 0 + p 1 * y 1 + p 2 * y 2)) * hk

theorem inner_kv_rotH (α : ℝ) (y : E) : ⟪kv k1 k2, rotH k1 k2 α y⟫ = ⟪kv k1 k2, y⟫ := by
  rw [ip, ip]
  simp only [rotH, kv, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (1 - Real.cos α) * (k1 * y 0 + k2 * y 1) * hk

theorem hasDerivAt_inner_rotH (α : ℝ) (p y : E) :
    HasDerivAt (fun t => ⟪p, rotH k1 k2 t y⟫) ⟪p, kx k1 k2 (rotH k1 k2 α y)⟫ α := by
  have e : (fun t => ⟪p, rotH k1 k2 t y⟫) = fun t =>
      Real.cos t * (⟪p, y⟫ - ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫) + Real.sin t * ⟪p, kx k1 k2 y⟫ +
        ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫ := funext fun t => inner_rotH t p y
  rw [e, inner_kx_rotH hk]
  have := (((Real.hasDerivAt_cos α).mul_const (⟪p, y⟫ - ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫)).add
    ((Real.hasDerivAt_sin α).mul_const ⟪p, kx k1 k2 y⟫)).add_const (⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫)
  convert this using 1
  ring

theorem hasDerivAt_inner_kx_rotH (α : ℝ) (p y : E) :
    HasDerivAt (fun t => ⟪p, kx k1 k2 (rotH k1 k2 t y)⟫)
      (⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫ - ⟪p, rotH k1 k2 α y⟫) α := by
  have e : (fun t => ⟪p, kx k1 k2 (rotH k1 k2 t y)⟫) = fun t =>
      Real.cos t * ⟪p, kx k1 k2 y⟫ - Real.sin t * (⟪p, y⟫ - ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫) :=
    funext fun t => inner_kx_rotH hk t p y
  rw [e, inner_rotH]
  have := ((Real.hasDerivAt_cos α).mul_const ⟪p, kx k1 k2 y⟫).sub
    ((Real.hasDerivAt_sin α).mul_const (⟪p, y⟫ - ⟪kv k1 k2, p⟫ * ⟪kv k1 k2, y⟫))
  convert this using 1
  ring

end trig

end Sphere.Proofs.M549Work
