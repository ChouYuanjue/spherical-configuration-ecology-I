import SphereTasks.Part4
import Mathlib.Analysis.MeanInequalities

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem inner_coords (x y : E) :
    ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

set_option maxHeartbeats 4000000 in
theorem verifiedM429 : M429 := by
  intro X hX hmirror
  dsimp only
  let z : Fin 5 → ℝ := ![(∑ i, X i 0)/(2*Real.sqrt 24), (∑ i, X i 1)/(2*Real.sqrt 24),
      (8/3-∑ i, X i 2 ^ 2)/8, (∑ i, (X i 0 ^ 2-X i 1 ^ 2))/(2*Real.sqrt 48),
      (∑ i, X i 0 * X i 1)/Real.sqrt 48]
  change ∀ m ε η : Fin 5 → ℝ, (∀ i, |z i-m i| ≤ ε i) → (∑ i, η i ^ 2) ≤ 1 → _
  have htrace : (∑ i, X i 0 ^ 2) + (∑ i, X i 1 ^ 2) + (∑ i, X i 2 ^ 2) = 8 := by
    have hunit (i : Fin 8) : X i 0 ^ 2 + X i 1 ^ 2 + X i 2 ^ 2 = 1 := by
      have h : ‖X i‖^2 = 1 := by rw [hX.2 i]; norm_num
      rw [← real_inner_self_eq_norm_sq, inner_coords, Fin.sum_univ_three] at h
      nlinarith [h]
    have ht := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hunit i)
    simp only [Finset.sum_add_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at ht
    norm_num at ht
    linarith
  have hnorm : ‖∑ i, X i‖^2 = (∑ i, X i 0)^2 + (∑ i, X i 1)^2 + (∑ i, X i 2)^2 := by
    rw [← real_inner_self_eq_norm_sq, inner_coords, Fin.sum_univ_three]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    ring
  have hs24 : (Real.sqrt 24)^2 = 24 := Real.sq_sqrt (by norm_num)
  have hs48 : (Real.sqrt 48)^2 = 48 := Real.sq_sqrt (by norm_num)
  have h24 : Real.sqrt 24 ≠ 0 := by positivity
  have h48 : Real.sqrt 48 ≠ 0 := by positivity
  have hbound : 96 * (∑ i, z i ^ 2) ≤ ‖∑ i, X i‖^2 + frameError X := by
    rw [hnorm]
    simp only [frameError, Fin.sum_univ_five, Fin.sum_univ_three, z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num only [Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_ofNat]
    simp only [Finset.sum_sub_distrib, ← pow_two, mul_comm]
    have hd24 (x : ℝ) : 96 * (x / (2 * Real.sqrt 24))^2 = x^2 := by
      field_simp
      nlinarith [hs24]
    have hd48 (x : ℝ) : 96 * (x / (2 * Real.sqrt 48))^2 = x^2 / 2 := by
      field_simp
      nlinarith [hs48]
    have hd48' (x : ℝ) : 96 * (x / Real.sqrt 48)^2 = 2*x^2 := by
      field_simp
      nlinarith [hs48]
    have hn1 := hd24 (∑ x, X x 0)
    have hn2 := hd24 (∑ x, X x 1)
    have hn3 := hd48 ((∑ x, X x 0^2) - (∑ x, X x 1^2))
    have hn4 := hd48' (∑ x, X x 0 * X x 1)
    have htracesq : ((∑ x, X x 0^2) + (∑ x, X x 1^2) + (∑ x, X x 2^2) - 8)^2 = 0 := by rw [htrace]; norm_num
    nlinarith [sq_nonneg (∑ x, X x 2), sq_nonneg (∑ x, X x 0 * X x 2),
      sq_nonneg (∑ x, X x 1 * X x 2), sq_nonneg ((∑ x, X x 0^2) + (∑ x, X x 1^2) + (∑ x, X x 2^2) - 8)]
  intro m ε η herr heta
  have hz : 0 ≤ ∑ i, z i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : 0 ≤ ∑ i, η i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have harg : 0 ≤ (‖∑ i, X i‖^2 + frameError X)/96 := by nlinarith
  have hr := Real.sq_sqrt harg
  have hrpos := Real.sqrt_nonneg ((‖∑ i, X i‖^2 + frameError X)/96)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ η z
  have hsum : (∑ i, η i * z i) ≤ Real.sqrt ((‖∑ i, X i‖^2 + frameError X)/96) := by
    have hp : (∑ i, η i^2) * (∑ i, z i^2) ≤ ∑ i, z i^2 := by nlinarith
    nlinarith
  have herrsum : (∑ i, η i*m i) ≤ (∑ i, η i*z i) + ∑ i, |η i| * ε i := by
    have hi (i : Fin 5) : η i*m i ≤ η i*z i + |η i| * ε i := by
      have hh := mul_le_mul_of_nonneg_left (herr i) (abs_nonneg (η i))
      have ht := le_abs_self (η i * (m i - z i))
      rw [abs_mul, abs_sub_comm] at ht
      nlinarith
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
    simpa only [Finset.sum_add_distrib] using hh
  dsimp [hStar]
  linarith
end Sphere.Proofs
