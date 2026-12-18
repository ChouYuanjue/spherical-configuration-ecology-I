/- Adapted from SphereWork/M537/Witness.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.First

/-!
# M537：编码处的一阶见证向量

在四个高度都为 `z`、`c = s` 的点组 `ring8 z z z z c c` 上取切向量
`a_j (e_z - z_j O_j) + b_j (e_z × O_j)`。步距二与步距一的一阶变化为
`A(i) = (1 - z²)(σ_i z (a_i + a_{i+2}) + (b_i - b_{i+2}))`，
`C(i) = (1 - z²)(σ_i z (1 + c)(a_{i+1} - a_i) + c (b_i - b_{i+1}))`，其中 `σ_i = (-1)^i`
（用到 `R(z)² = 1 - z²` 与 `2c² = 1`）。取 `a = (8,1,8,0,3,3,3,0)`、`b = (8,0,-8,1,-2,0,2,-1)`
及其循环移位，在编码处除第 `i₀` 条外的步距二行与全部步距一行都为负，而步距二行之和为正。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 切向量的坐标 -/

/-- 竖直方向 `e_z - z_j O_j`。 -/
def Zv (Y : Points 8) (j : Fin 8) : E :=
  xyz (-(Y j 2 * Y j 0)) (-(Y j 2 * Y j 1)) (1 - Y j 2 ^ 2)

/-- 方位方向 `e_z × O_j`。 -/
def Fv (Y : Points 8) (j : Fin 8) : E := xyz (-(Y j 1)) (Y j 0) 0

def wit (Y : Points 8) (a b : Fin 8 → ℝ) : Points 8 := fun j => a j • Zv Y j + b j • Fv Y j

def sg (i : Fin 8) : ℝ := (-1) ^ i.val

/-- 四个高度相同的点组。 -/
def Y0 (z c : ℝ) : Points 8 := ring8 z z z z c c

section rows
variable {z c : ℝ} (hr : R z ^ 2 = 1 - z ^ 2) (a b : Fin 8 → ℝ)
include hr

theorem rowA (hc : 2 * c ^ 2 = 1) (i : Fin 8) :
    edgeD (Y0 z c) (wit (Y0 z c) a b) i (i + 2) =
      (1 - z ^ 2) * (sg i * z * (a i + a (i + 2)) + (b i - b (i + 2))) := by
  have e1 : R z * R z = 1 - z ^ 2 := by rw [← sq]; exact hr
  have e2 : R z * c * (R z * c) = (1 - z ^ 2) / 2 := by
    have : R z * c * (R z * c) = R z ^ 2 * c ^ 2 := by ring
    rw [this, hr]
    have hc2 : c ^ 2 = 1 / 2 := by linarith
    rw [hc2]; ring
  fin_cases i <;>
    simp [edgeD, wit, Zv, Fv, Y0, ring8, inner_xyz, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, sg, xyz_apply0, xyz_apply1, xyz_apply2] <;>
    simp only [e1, e2] <;> ring

theorem rowC (i : Fin 8) :
    edgeD (Y0 z c) (wit (Y0 z c) a b) i (i + 1) =
      (1 - z ^ 2) * (sg i * z * (1 + c) * (a (i + 1) - a i) + c * (b i - b (i + 1))) := by
  fin_cases i <;>
    simp [edgeD, wit, Zv, Fv, Y0, ring8, inner_xyz, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, sg, xyz_apply0, xyz_apply1, xyz_apply2] <;>
    rw [← hr] <;> ring

end rows

/-! ## 见证系数 -/

def a0 : Fin 8 → ℝ := ![8, 1, 8, 0, 3, 3, 3, 0]
def b0 : Fin 8 → ℝ := ![8, 0, -8, 1, -2, 0, 2, -1]

/-- 循环移位的见证系数。 -/
def aS (i₀ : Fin 8) (j : Fin 8) : ℝ := sg i₀ * a0 (j - i₀)
def bS (i₀ : Fin 8) (j : Fin 8) : ℝ := b0 (j - i₀)

/-- 基本见证的行（除去正因子 `1 - z²`）。 -/
def baseA (z : ℝ) (k : Fin 8) : ℝ := sg k * z * (a0 k + a0 (k + 2)) + (b0 k - b0 (k + 2))
def baseC (z c : ℝ) (k : Fin 8) : ℝ :=
  sg k * z * (1 + c) * (a0 (k + 1) - a0 k) + c * (b0 k - b0 (k + 1))

theorem sg_mul_sub (i i₀ : Fin 8) : sg i * sg i₀ = sg (i - i₀) := by
  unfold sg
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (i - i₀).val)]
  congr 1
  revert i i₀
  decide

theorem shiftA (z : ℝ) (i₀ i : Fin 8) :
    sg i * z * (aS i₀ i + aS i₀ (i + 2)) + (bS i₀ i - bS i₀ (i + 2)) = baseA z (i - i₀) := by
  unfold aS bS baseA
  have h1 : i + 2 - i₀ = i - i₀ + 2 := by abel
  rw [h1, ← sg_mul_sub i i₀]
  ring

theorem shiftC (z c : ℝ) (i₀ i : Fin 8) :
    sg i * z * (1 + c) * (aS i₀ (i + 1) - aS i₀ i) + c * (bS i₀ i - bS i₀ (i + 1)) =
      baseC z c (i - i₀) := by
  unfold aS bS baseC
  have h1 : i + 1 - i₀ = i - i₀ + 1 := by abel
  rw [h1, ← sg_mul_sub i i₀]
  ring

section signs
variable {z c : ℝ} (hz : 0.511 < z) (hz' : z < 0.5111)
include hz hz'

theorem baseA_neg (k : Fin 8) (hk : k ≠ 0) : baseA z k < 0 := by
  fin_cases k <;> simp [baseA, a0, b0, sg] at hk ⊢ <;> nlinarith

theorem baseC_neg (hc : 0.7071 < c) (hc' : c < 0.70711) (k : Fin 8) : baseC z c k < 0 := by
  fin_cases k <;> simp [baseC, a0, b0, sg] <;> nlinarith

theorem baseA_sum : 0 < ∑ k, baseA z k := by
  simp [Fin.sum_univ_eight, baseA, a0, b0, sg]
  nlinarith

end signs

/-! ## 编码处的代入 -/

theorem cq_sq : 2 * cq ^ 2 = 1 := by
  unfold cq
  rw [div_pow, sqrt2_sq]; norm_num

theorem cq_bounds : 0.7071 < cq ∧ cq < 0.70711 := by
  have := sqrt2_bounds
  unfold cq
  constructor <;> linarith

theorem Rzq_sq : R zq ^ 2 = 1 - zq ^ 2 := R_sq (by unfold zq; rw [sq_sqrt_q]; linarith [q_bounds.2])

theorem zq_bounds : 0.511 < zq ∧ zq < 0.5111 := sqrt_q_bounds

theorem one_sub_zq_pos : 0 < 1 - zq ^ 2 := by
  unfold zq; rw [sq_sqrt_q]; linarith [q_bounds.2]

/-- 第 `i₀` 个见证向量。 -/
def wv (i₀ : Fin 8) : Points 8 := wit optEight (aS i₀) (bS i₀)

theorem wv_A (i₀ i : Fin 8) :
    edgeD optEight (wv i₀) i (i + 2) = (1 - zq ^ 2) * baseA zq (i - i₀) := by
  have h := rowA Rzq_sq (aS i₀) (bS i₀) cq_sq i
  rw [← shiftA]
  rw [wv, optEight_ring8]
  exact h

theorem wv_C (i₀ i : Fin 8) :
    edgeD optEight (wv i₀) i (i + 1) = (1 - zq ^ 2) * baseC zq cq (i - i₀) := by
  have h := rowC Rzq_sq (c := cq) (aS i₀) (bS i₀) i
  rw [← shiftC]
  rw [wv, optEight_ring8]
  exact h

theorem wv_A_neg (i₀ i : Fin 8) (hi : i ≠ i₀) : edgeD optEight (wv i₀) i (i + 2) < 0 := by
  rw [wv_A]
  obtain ⟨h1, h2⟩ := zq_bounds
  exact mul_neg_of_pos_of_neg one_sub_zq_pos (baseA_neg h1 h2 _ (sub_ne_zero.mpr hi))

theorem wv_C_neg (i₀ i : Fin 8) : edgeD optEight (wv i₀) i (i + 1) < 0 := by
  rw [wv_C]
  obtain ⟨h1, h2⟩ := zq_bounds
  obtain ⟨h3, h4⟩ := cq_bounds
  exact mul_neg_of_pos_of_neg one_sub_zq_pos (baseC_neg h1 h2 h3 h4 _)

theorem wv_A_sum (i₀ : Fin 8) : 0 < ∑ i, edgeD optEight (wv i₀) i (i + 2) := by
  simp_rw [wv_A]
  rw [← Finset.mul_sum]
  have hre : ∑ i, baseA zq (i - i₀) = ∑ k, baseA zq k :=
    Equiv.sum_comp (Equiv.subRight i₀) (baseA zq)
  rw [hre]
  obtain ⟨h1, h2⟩ := zq_bounds
  exact mul_pos one_sub_zq_pos (baseA_sum h1 h2)

end Sphere.Proofs.M549Work
