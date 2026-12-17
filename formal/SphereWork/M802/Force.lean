import SphereWork.M802.Simplex

/-!
# M802：驻点处的切向力

驻点条件对只在一点非零的切向量场给出：该点受到的力
`∑_j g(⟪X q, X j⟫) X j` 在该点的切平面上为零。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace Sphere.Work.M802
open Sphere Sphere.Tasks

/-- 对称数组的成对求和。 -/
theorem pair_sum {n : ℕ} (S : Fin n → Fin n → ℝ) (hS : ∀ i j, S i j = S j i) :
    2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), S i j =
      ∑ i, ∑ j, S i j - ∑ i, S i i := by
  let g := fun i j : Fin n => if i < j then S i j else 0
  have e : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), S i j = ∑ i, ∑ j, g i j := by
    simp only [Finset.sum_filter, g]
  have rev : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), S i j = ∑ i, ∑ j, g j i := by
    rw [e, Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs; rw [e]
  conv_lhs => rhs; rw [rev]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  have eq : S i i = ∑ j, if i = j then S i j else 0 := by simp
  rw [eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [g, h, h.not_gt, h.ne]
  · simp [g]
  · simp [g, h, h.not_gt, h.ne', hS i j]

/-- 驻点处一点所受的力没有切向分量。 -/
theorem tangent_force {f : ℝ → ℝ} {n : ℕ} {X : Points n} (hst : Stationary f X) (q : Fin n)
    (τ : E) (hτ : ⟪X q, τ⟫ = 0) : ∑ j, deriv f ⟪X q, X j⟫ * ⟪τ, X j⟫ = 0 := by
  classical
  let v : Points n := fun k => if k = q then τ else 0
  have ht : Tangent X v := by
    intro k
    by_cases h : k = q
    · subst h; simp [v, hτ]
    · simp [v, h]
  have h0 := hst v ht
  have hp := pair_sum (fun i j => deriv f ⟪X i, X j⟫ * edgeD X v i j) (fun i j => by
    simp only [edgeD]; rw [real_inner_comm (X i) (X j), real_inner_comm (v i) (X j),
      real_inner_comm (X i) (v j)]; ring)
  simp only [firstVar] at h0
  rw [h0, mul_zero] at hp
  have hd : ∑ i, deriv f ⟪X i, X i⟫ * edgeD X v i i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i = q
    · subst h
      have hτ' : ⟪τ, X i⟫ = 0 := by rw [real_inner_comm]; exact hτ
      simp [edgeD, v, hτ, hτ']
    · simp [edgeD, v, h]
  have hfull : ∑ i, ∑ j, deriv f ⟪X i, X j⟫ * edgeD X v i j =
      2 * ∑ j, deriv f ⟪X q, X j⟫ * ⟪τ, X j⟫ := by
    simp only [edgeD, mul_add, Finset.sum_add_distrib]
    have a : ∑ i, ∑ j, deriv f ⟪X i, X j⟫ * ⟪v i, X j⟫ = ∑ j, deriv f ⟪X q, X j⟫ * ⟪τ, X j⟫ := by
      rw [Finset.sum_eq_single q]
      · simp [v]
      · intro i _ h; simp [v, h]
      · simp
    have b : ∑ i, ∑ j, deriv f ⟪X i, X j⟫ * ⟪X i, v j⟫ =
        ∑ j, deriv f ⟪X q, X j⟫ * ⟪τ, X j⟫ := by
      rw [Finset.sum_comm, Finset.sum_eq_single q]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [v, real_inner_comm (X i) (X q), real_inner_comm (X i) τ]
      · intro j _ h; simp [v, h]
      · simp
    rw [a, b]; ring
  rw [hfull, hd, sub_zero] at hp
  linarith

end Sphere.Work.M802
