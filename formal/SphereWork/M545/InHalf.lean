import SphereWork.M545.Main3

/-!
# M545：`inHalf` 族的性质

`inHalf M u v ψ` 关于竖轴半转对称，步距二内积都等于 `M`。基准反棱柱 `inHalf (q+δ) 0 0 0`
的其余内积至多 `M - 2δ`（步距一为 `q - (1 + √2/2)δ`）。参数映射在编码处光滑，故
`dist (inHalf (q+δ) u v ψ) optEight ≤ C(|δ| + |u| + |v| + |ψ|)`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

theorem ring8_sym (a b h e c s : ℝ) (i : Fin 8) :
    ring8 a b h e c s (i + 4) = tau (ring8 a b h e c s i) := by
  fin_cases i <;> simp [ring8, tau, xyz]

theorem inHalf_sym (M u v ψ : ℝ) (i : Fin 8) :
    inHalf M u v ψ (i + 4) = tau (inHalf M u v ψ i) := by
  rw [inHalf_ring8]; exact ring8_sym _ _ _ _ _ _ i

section hgt
variable {M u v ψ : ℝ} (hM : 0 ≤ M)
  (ha : (Real.sqrt M * Real.exp u) ^ 2 ≤ 1) (hb : (Real.sqrt M * Real.exp v) ^ 2 ≤ 1)
  (hh : (Real.sqrt M * Real.exp (-u)) ^ 2 ≤ 1) (he : (Real.sqrt M * Real.exp (-v)) ^ 2 ≤ 1)
include hM ha hb hh he

theorem inHalf_A (k : Fin 8) : ⟪inHalf M u v ψ k, inHalf M u v ψ (k + 2)⟫ = M := by
  have hc : Real.cos (Real.pi / 4 + ψ) ^ 2 + Real.sin (Real.pi / 4 + ψ) ^ 2 = 1 := by
    exact Real.cos_sq_add_sin_sq _
  have e1 : Real.sqrt M * Real.exp u * (Real.sqrt M * Real.exp (-u)) = M := by
    rw [show Real.sqrt M * Real.exp u * (Real.sqrt M * Real.exp (-u)) =
      Real.sqrt M ^ 2 * (Real.exp u * Real.exp (-u)) by ring, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one, Real.sq_sqrt hM]
  have e2 : Real.sqrt M * Real.exp v * (Real.sqrt M * Real.exp (-v)) = M := by
    rw [show Real.sqrt M * Real.exp v * (Real.sqrt M * Real.exp (-v)) =
      Real.sqrt M ^ 2 * (Real.exp v * Real.exp (-v)) by ring, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one, Real.sq_sqrt hM]
  rw [inHalf_ring8, ip_ring8 ha hb hh he hc]
  fin_cases k <;> simp [tab, e1, e2]

end hgt

/-- 基准反棱柱的其余内积。 -/
theorem base_nonA {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (i j : Fin 8) (hij : i < j)
    (hA : ¬ isA i j) :
    ⟪inHalf (codeQ + δ) 0 0 0 i, inHalf (codeQ + δ) 0 0 0 j⟫ ≤ codeQ + δ - 2 * δ := by
  have hq := q_bounds
  have hs2 := sqrt2_bounds
  have hM : 0 ≤ codeQ + δ := by linarith
  set z := Real.sqrt (codeQ + δ) with hz
  have hz2 : z ^ 2 = codeQ + δ := Real.sq_sqrt hM
  have hz1 : z ^ 2 ≤ 1 := by rw [hz2]; linarith
  have hc : Real.cos (Real.pi / 4 + 0) ^ 2 + Real.sin (Real.pi / 4 + 0) ^ 2 = 1 := by
    exact Real.cos_sq_add_sin_sq _
  have hcs : Real.cos (Real.pi / 4 + 0) = Real.sqrt 2 / 2 ∧
      Real.sin (Real.pi / 4 + 0) = Real.sqrt 2 / 2 := by
    rw [add_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]; exact ⟨rfl, rfl⟩
  have hR : R z * R z = 1 - (codeQ + δ) := by rw [← sq, R_sq hz1, hz2]
  have hqh : (1 - codeQ) * (Real.sqrt 2 / 2) = 2 * codeQ := q_half'
  have hP : Qp z z (Real.sqrt 2 / 2) ≤ codeQ + δ - 2 * δ := by
    unfold Qp
    rw [mul_assoc, ← mul_assoc (R z), hR]
    nlinarith
  have hQ : Qm z z (Real.sqrt 2 / 2) ≤ codeQ + δ - 2 * δ := by
    unfold Qm
    rw [mul_assoc, ← mul_assoc (R z), hR]
    have : 0 ≤ (1 - (codeQ + δ)) * (Real.sqrt 2 / 2) := by
      apply mul_nonneg <;> linarith
    nlinarith
  have hD : 2 * z ^ 2 - 1 ≤ codeQ + δ - 2 * δ := by rw [hz2]; linarith
  rw [inHalf_ring8]
  simp only [Real.exp_zero, mul_one, neg_zero]
  rw [ip_ring8 hz1 hz1 hz1 hz1 hc, hcs.1, hcs.2]
  fin_cases i <;> fin_cases j <;> simp [isA] at hij hA <;> simp [tab] <;> linarith

end Sphere.Work.M545
