import SphereTasks.Part1B

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M122Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private def fin1Equiv : (Fin 1 → Fin 3) ≃ Fin 3 where
  toFun f := f 0
  invFun a _ := a
  left_inv f := funext fun i => by fin_cases i; rfl
  right_inv _ := rfl

private def fin2Equiv : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := Prod.ext rfl rfl

end M122Work
open M122Work

theorem verifiedM122 (hM121 : M121) : M122 := by
  intro n X hX
  constructor
  · have hm := hM121 n 1 X hX
    have hts : tensorSq X 1 = ‖∑ i : Fin n, X i‖ ^ 2 := by
      unfold tensorSq
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
      refine (Fintype.sum_equiv fin1Equiv _ (fun b : Fin 3 => (∑ i : Fin n, X i b) ^ 2) fun f => ?_).trans ?_
      · simp [fin1Equiv]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp [sq]
    linarith
  · have hm := hM121 n 2 X hX
    have hts : tensorSq X 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin n, X i a * X i b) ^ 2 := by
      unfold tensorSq
      rw [Fintype.sum_equiv fin2Equiv _ (fun p : Fin 3 × Fin 3 => (∑ i : Fin n, X i p.1 * X i p.2) ^ 2)]
      · exact Fintype.sum_prod_type _
      · intro f
        simp [fin2Equiv, Fin.prod_univ_two]
    have htrace : ∑ a : Fin 3, ∑ i : Fin n, X i a * X i a = (n : ℝ) := by
      rw [Finset.sum_comm]
      have h1 (i : Fin n) : ∑ a : Fin 3, X i a * X i a = 1 := by
        rw [← inner_eq_sum_fin3, real_inner_self_eq_norm_sq, hX i, one_pow]
      simp [h1]
    have hframe : frameError X = tensorSq X 2 - (n : ℝ) ^ 2 / 3 := by
      rw [hts]
      unfold frameError
      have hexp (a b : Fin 3) :
          ((∑ i : Fin n, X i a * X i b) - (if a = b then (n : ℝ) / 3 else 0)) ^ 2 =
          (∑ i : Fin n, X i a * X i b) ^ 2 -
            2 * (if a = b then (n : ℝ) / 3 else 0) * (∑ i : Fin n, X i a * X i b) +
            (if a = b then (n : ℝ) / 3 else 0) ^ 2 := by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcross :
          ∑ a : Fin 3, ∑ b : Fin 3,
            2 * (if a = b then (n : ℝ) / 3 else 0) * (∑ i : Fin n, X i a * X i b) =
          2 * ((n : ℝ) ^ 2 / 3) := by
        have hrow (a : Fin 3) :
            ∑ b : Fin 3, 2 * (if a = b then (n : ℝ) / 3 else 0) * (∑ i : Fin n, X i a * X i b) =
            2 * ((n : ℝ) / 3) * (∑ i : Fin n, X i a * X i a) := by
          simp
        simp_rw [hrow, ← Finset.mul_sum, htrace]
        ring
      have hconst :
          ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (n : ℝ) / 3 else 0) ^ 2 = (n : ℝ) ^ 2 / 3 := by
        simp
        ring
      rw [hcross, hconst]
      ring
    linarith

end Sphere.Proofs
