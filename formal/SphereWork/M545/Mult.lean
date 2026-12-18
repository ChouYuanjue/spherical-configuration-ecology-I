import SphereWork.M545.Norm

/-!
# M545：编码处的乘子与奇方向曲率

对有限正谱 `f = c + ∑ w_j e^{λ_j t}` 记 `β_f = ∑ w_j λ_j eightBeta λ_j`。由 M535，
编码处 `firstVar f = -β_f ∑ edgeD (i, i+2)`；半转奇方向上的约束二阶型
`secondVar f + β_f ∑ (2⟪v_i, v_{i+2}⟫ - q(‖v_i‖² + ‖v_{i+2}‖²))` 为正。
两条引理取自本人已合并的 `SphereWork/M537/Code.lean`（PR #826），其中编码各内积小于一
改由 `optEight_inner_lt` 直接给出，不再使用 M519。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section mult
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hM535 : M535) (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j)
include hM535 hf hpos

/-- 编码处的一阶变分。 -/
theorem firstVar_code (v : Points 8) (hv : Tangent optEight v) :
    firstVar f optEight v = -betaF w lam * ∑ i, edgeD optEight v i (i + 2) := by
  rw [firstVar_atoms hf (fun j => (hpos j).2) optEight_inner_lt v, betaF, neg_mul,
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
  rw [secondVar_atoms hf (fun j => (hpos j).2) optEight_inner_lt v, betaF,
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

end Sphere.Work.M545
