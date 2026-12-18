import SphereWork.M545.Spec

/-!
# M545：编码点与有限正谱的乘子

编码 `optEight` 就是 `inHalf q 0 0 0`，即四个高度都为 `√q`、`θ = π/4` 的 `ring8`。
对有限正谱 `f = c + ∑ w_j e^{λ_j t}` 记 `β_f = ∑ w_j λ_j eightBeta λ_j`，由 M535 它为正。
本文件复制自本人已合并的 `SphereWork/M537/` 同名文件（PR #826），删去了用到 M519 的
两条引理（改写后见 `Mult.lean`）。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-! ## 编码常数（取自本人 PR #820 中的 `Curve.lean`） -/

theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt2_bounds : 1.41421 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem q_pos : 0 < codeQ := by unfold codeQ; positivity

theorem q_mul : codeQ * (1 + 2 * Real.sqrt 2) = 1 := by
  unfold codeQ
  have : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  field_simp

theorem q_poly : 7 * codeQ ^ 2 + 2 * codeQ - 1 = 0 := by
  have h := q_mul
  have hs := sqrt2_sq
  have hq : codeQ * (2 * Real.sqrt 2) = 1 - codeQ := by linarith
  have h2 : codeQ ^ 2 * 8 = (1 - codeQ) ^ 2 := by
    have : (codeQ * (2 * Real.sqrt 2)) ^ 2 = (1 - codeQ) ^ 2 := by rw [hq]
    nlinarith [this]
  nlinarith [h2]

theorem q_bounds : 0.2612 < codeQ ∧ codeQ < 0.26121 := by
  have h := q_mul
  have hs := sqrt2_bounds
  have hq := q_pos
  constructor <;> nlinarith

/-- `√q` 的记号。 -/
theorem sq_sqrt_q : Real.sqrt codeQ ^ 2 = codeQ := Real.sq_sqrt q_pos.le

theorem sqrt_q_pos : 0 < Real.sqrt codeQ := Real.sqrt_pos.mpr q_pos

theorem sqrt_q_bounds : 0.511 < Real.sqrt codeQ ∧ Real.sqrt codeQ < 0.5111 := by
  have h := sq_sqrt_q
  have hq := q_bounds
  have hp := sqrt_q_pos
  constructor <;> nlinarith

/-! ## 编码点的坐标 -/

theorem polar_congr {z z' a a' : ℝ} (hz : z = z') (ha : a = a') : polar z a = polar z' a' := by
  rw [hz, ha]

theorem optEight_inHalf : optEight = inHalf codeQ 0 0 0 := by
  funext j
  fin_cases j <;> refine polar_congr ?_ ?_ <;> simp <;> ring

/-- 编码点的 `ring8` 形式。 -/
def zq : ℝ := Real.sqrt codeQ
def cq : ℝ := Real.sqrt 2 / 2

theorem optEight_ring8 : optEight = ring8 zq zq zq zq cq cq := by
  rw [optEight_inHalf, inHalf_ring8, Real.exp_zero, neg_zero, Real.exp_zero, mul_one, add_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  rfl

/-! ## 构型的内积 -/

theorem inner_lt_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) : ⟪x, y⟫ < 1 := by
  have h := norm_sub_sq_real x y
  rw [hx, hy] at h
  have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  nlinarith

theorem config_inner_lt {n : ℕ} {X : Points n} (hX : Configuration X) :
    ∀ i j, i < j → ⟪X i, X j⟫ < 1 :=
  fun i j hij => inner_lt_one (hX.2 i) (hX.2 j) (hX.1.ne hij.ne)

/-! ## 乘子与奇方向曲率 -/

section mult
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}

/-- 有限正谱的步距二乘子。 -/
def betaF (w lam : Fin k → ℝ) : ℝ := ∑ j, w j * lam j * eightBeta (lam j)

theorem betaF_pos (hM535 : M535) (hk : 0 < k) (hpos : ∀ j, 0 < w j ∧ 0 < lam j) :
    0 < betaF w lam := by
  unfold betaF
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  exact mul_pos (mul_pos (hpos j).1 (hpos j).2) (hM535 (lam j) (hpos j).2).1

end mult

end Sphere.Work.M545
