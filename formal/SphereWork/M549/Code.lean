/- Adapted from SphereWork/M537/Code.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Spec

/-!
# M537：编码点与 M535 的推论

编码 `optEight` 就是 `inHalf q 0 0 0`，即四个高度都为 `√q`、`θ = π/4` 的 `ring8`。
对有限正谱 `f = c + ∑ w_j e^{λ_j t}` 记 `β_f = ∑ w_j λ_j eightBeta λ_j`，由 M535 它为正，
并且编码处 `firstVar f = -β_f ∑_i edgeD (i, i+2)`；半转奇方向上的约束二阶型
`secondVar f + β_f ∑ (2⟪v_i, v_{i+2}⟫ - q(‖v_i‖² + ‖v_{i+2}‖²))` 是各原子 `oddCurvature` 的正组合。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 编码常数（取自@Fenyutanchan PR #820 中的 `Curve.lean`） -/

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

variable (hM535 : M535) (hM519 : M519)
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j)
include hM535 hM519 hf hpos

/-- 编码处的一阶变分。 -/
theorem firstVar_code (v : Points 8) (hv : Tangent optEight v) :
    firstVar f optEight v = -betaF w lam * ∑ i, edgeD optEight v i (i + 2) := by
  rw [firstVar_atoms hf (fun j => (hpos j).2) (config_inner_lt hM519.1) v, betaF, neg_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := (hM535 (lam l) (hpos l).2).2.2.1 v hv
  have : firstVar (softExp (lam l)) optEight v =
      -(eightBeta (lam l) * ∑ i, edgeD optEight v i (i + 2)) := by linarith
  rw [this]
  ring

/-- 编码处半转奇方向的约束二阶型为正。 -/
theorem oddCurv_code (hk : 0 < k) (v : Points 8) (hv : Tangent optEight v)
    (hrot : ¬ Rotational optEight v) (hA : ∀ i, edgeD optEight v i (i + 2) = 0)
    (hodd : ∀ i, v (i + 4) = -(halfTurn (xyz 0 0 1) (v i))) :
    0 < secondVar f optEight v + betaF w lam *
      ∑ i, (2 * ⟪v i, v (i + 2)⟫ - codeQ * (‖v i‖ ^ 2 + ‖v (i + 2)‖ ^ 2)) := by
  rw [secondVar_atoms hf (fun j => (hpos j).2) (config_inner_lt hM519.1) v, betaF,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro l _
  have h := (hM535 (lam l) (hpos l).2).2.2.2 v hv hrot hA hodd
  unfold oddCurvature at h
  have hwl : 0 < w l * lam l := mul_pos (hpos l).1 (hpos l).2
  have : w l * lam l * secondVar (softExp (lam l)) optEight v +
      w l * lam l * eightBeta (lam l) *
        ∑ i, (2 * ⟪v i, v (i + 2)⟫ - codeQ * (‖v i‖ ^ 2 + ‖v (i + 2)‖ ^ 2)) =
      w l * lam l * (secondVar (softExp (lam l)) optEight v + eightBeta (lam l) *
        ∑ i, (2 * ⟪v i, v (i + 2)⟫ - codeQ * (‖v i‖ ^ 2 + ‖v (i + 2)‖ ^ 2))) := by ring
  rw [this]
  exact mul_pos hwl h

end mult

end Sphere.Proofs.M549Work
