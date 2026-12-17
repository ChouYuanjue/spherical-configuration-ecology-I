import SphereWork.M816.CurveDeriv

/-!
# M816：两个投影内积相等时的第二镜面

若 `⟪p₁, p₃⟫ = ⟪p₂, p₃⟫`，则在镜面内 `p₁, p₂` 关于 `p₃` 所在直线对称，
以 `v = (u × p₃)/r` 为法向的反射交换 `p₁, p₂`，固定 `p₃`、`u` 与 `e = -2(p₁ + p₂ + p₃)`，
因而保持七点，且 `v ⊥ u`。另证：`⟪e, u × p₃⟫ = 0` 时必有 `⟪p₁, p₃⟫ = ⟪p₂, p₃⟫`。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M816
open Sphere Sphere.Tasks

theorem plane_expand {u p3 x : E} (huu : ⟪u, u⟫ = 1) (h3u : ⟪p3, u⟫ = 0)
    (hxu : ⟪x, u⟫ = 0) :
    ⟪p3, p3⟫ • x = ⟪x, p3⟫ • p3 + ⟪x, cross u p3⟫ • cross u p3 := by
  have := frame_expand huu h3u x
  rw [hxu, mul_zero, zero_smul, add_zero] at this
  exact this

theorem e_eq {e p1 p2 p3 : E} (hsum : e + (2 : ℝ) • (p1 + p2 + p3) = 0) :
    e = (-2 : ℝ) • (p1 + p2 + p3) := by
  rw [eq_neg_of_add_eq_zero_left hsum]; module

/-- `⟪e, u × p₃⟫ = 0` 时前两个投影与 `p₃` 的内积相等。 -/
theorem eq_of_perp {e p1 p2 p3 u : E} {r : ℝ} (H : Hyp e p1 p2 p3 u r) (hr : 0 < r)
    (h0 : ⟪e, cross u p3⟫ = 0) : ⟪p1, p3⟫ = ⟪p2, p3⟫ := by
  have hmu : ⟪p1 + p2, u⟫ = 0 := by rw [inner_add_left, H.h1u, H.h2u, add_zero]
  have hJ3 : ⟪p3, cross u p3⟫ = 0 := by rw [real_inner_comm]; exact cross_f u p3
  have hmJ : ⟪p1 + p2, cross u p3⟫ = 0 := by
    have he := e_eq H.hsum
    rw [he, real_inner_smul_left, inner_add_left, hJ3, add_zero] at h0
    linarith
  have hexp := plane_expand H.huu H.h3u hmu
  rw [hmJ, zero_smul, add_zero, H.h33] at hexp
  have hz : ⟪p1 - p2, p1 + p2⟫ = 0 := by
    simp only [inner_add_right, inner_sub_left, H.h11, H.h22, real_inner_comm p1 p2]
    ring
  have key : r ^ 2 * ⟪p1 - p2, p1 + p2⟫ = ⟪p1 + p2, p3⟫ * ⟪p1 - p2, p3⟫ := by
    have := congrArg (fun z => ⟪p1 - p2, z⟫) hexp
    simp only [real_inner_smul_right] at this
    linarith
  rw [hz, mul_zero] at key
  have hmp : ⟪p1 + p2, p3⟫ ≠ 0 := by
    intro hc
    apply H.hm
    have h2 : (r ^ 2) • (p1 + p2) = 0 := by rw [hexp, hc, zero_smul]
    exact (smul_eq_zero.mp h2).resolve_left (by positivity)
  have hd : ⟪p1 - p2, p3⟫ = 0 := (mul_eq_zero.mp key.symm).resolve_left hmp
  rw [inner_sub_left] at hd
  linarith

/-- 交换前两对的反射。 -/
theorem refl_case {e p1 p2 p3 u : E} {r h : ℝ} (huu : ⟪u, u⟫ = 1) (h1u : ⟪p1, u⟫ = 0)
    (h2u : ⟪p2, u⟫ = 0) (h3u : ⟪p3, u⟫ = 0)
    (h11 : ⟪p1, p1⟫ = r ^ 2) (h22 : ⟪p2, p2⟫ = r ^ 2) (h33 : ⟪p3, p3⟫ = r ^ 2)
    (hsum : e + (2 : ℝ) • (p1 + p2 + p3) = 0) (d12 : p1 ≠ p2) (hr : 0 < r)
    (heq : ⟪p1, p3⟫ = ⟪p2, p3⟫) :
    ∃ v : E, Mirror (canon e p1 p2 p3 u h) v ∧ ⟪u, v⟫ = 0 := by
  set J := cross u p3 with hJdef
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hJJ : ⟪J, J⟫ = r ^ 2 := by rw [hJdef, cross_norm huu h3u, h33]
  have hJu : ⟪J, u⟫ = 0 := cross_u u p3
  have hJ3 : ⟪p3, J⟫ = 0 := by rw [real_inner_comm]; exact cross_f u p3
  have hJu' : ⟪u, J⟫ = 0 := by rw [real_inner_comm]; exact hJu
  -- 平面内的展开
  have e1 := plane_expand huu h3u h1u
  have e2 := plane_expand huu h3u h2u
  rw [h33, heq] at e1
  rw [h33] at e2
  set a := ⟪p2, p3⟫
  set b1 := ⟪p1, J⟫
  set b2 := ⟪p2, J⟫
  have n1 : r ^ 2 * r ^ 2 = a * a + b1 * b1 := by
    have := congrArg (fun z => ⟪p1, z⟫) e1
    simp only [real_inner_smul_right, inner_add_right, h11] at this
    rw [heq] at this
    linarith
  have n2 : r ^ 2 * r ^ 2 = a * a + b2 * b2 := by
    have := congrArg (fun z => ⟪p2, z⟫) e2
    simp only [real_inner_smul_right, inner_add_right, h22] at this
    linarith
  have hp1 : p1 = (r ^ 2)⁻¹ • (a • p3 + b1 • J) := by
    rw [← e1, smul_smul, inv_mul_cancel₀ hr2, one_smul]
  have hp2 : p2 = (r ^ 2)⁻¹ • (a • p3 + b2 • J) := by
    rw [← e2, smul_smul, inv_mul_cancel₀ hr2, one_smul]
  have hb : b2 = -b1 := by
    have hsq : (b2 - b1) * (b2 + b1) = 0 := by linear_combination n1 - n2
    rcases mul_eq_zero.mp hsq with h0 | h0
    · exfalso
      apply d12
      rw [hp1, hp2, show b2 = b1 by linarith]
    · linarith
  have hdiff : p1 - (2 / r ^ 2 * b1) • J = p2 := by
    rw [hp1, hp2, hb]; module
  have hdiff' : p2 - (2 / r ^ 2 * b2) • J = p1 := by
    rw [hp1, hp2, hb]; module
  have heJ : ⟪e, J⟫ = 0 := by
    rw [e_eq hsum, real_inner_smul_left, inner_add_left, inner_add_left, hJ3]
    show -2 * (b1 + b2 + 0) = 0
    rw [hb]; ring
  -- 反射
  set v : E := r⁻¹ • J with hv
  have hvv : ⟪v, v⟫ = 1 := by
    rw [hv, real_inner_smul_left, real_inner_smul_right, hJJ]; field_simp
  have hvn : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hvv
    nlinarith [norm_nonneg v]
  have huv : ⟪u, v⟫ = 0 := by
    rw [hv, real_inner_smul_right, real_inner_comm, hJu, mul_zero]
  have hR : ∀ x : E, reflection v x = x - (2 / r ^ 2 * ⟪x, J⟫) • J := by
    intro x
    rw [reflection, hv, real_inner_smul_right, smul_smul]
    congr 2
    field_simp
  have hRpm : ∀ (p : E) (c : ℝ), reflection v (p + c • u) =
      p + c • u - (2 / r ^ 2 * ⟪p, J⟫) • J := by
    intro p c
    rw [hR, inner_add_left, real_inner_smul_left, hJu', mul_zero, add_zero]
  refine ⟨v, ⟨hvn, preserves_of ![0, 3, 4, 1, 2, 5, 6] (by decide) ?_⟩, huv⟩
  intro i
  fin_cases i
  · show reflection v e = e
    rw [hR, heJ, mul_zero, zero_smul, sub_zero]
  · show reflection v (p1 + h • u) = p2 + h • u
    rw [hRpm, ← hdiff]; abel
  · show reflection v (p1 + (-h) • u) = p2 + (-h) • u
    rw [hRpm, ← hdiff]; abel
  · show reflection v (p2 + h • u) = p1 + h • u
    rw [hRpm, ← hdiff']; abel
  · show reflection v (p2 + (-h) • u) = p1 + (-h) • u
    rw [hRpm, ← hdiff']; abel
  · show reflection v (p3 + h • u) = p3 + h • u
    rw [hRpm, hJ3, mul_zero, zero_smul, sub_zero]
  · show reflection v (p3 + (-h) • u) = p3 + (-h) • u
    rw [hRpm, hJ3, mul_zero, zero_smul, sub_zero]

end Sphere.Work.M816
