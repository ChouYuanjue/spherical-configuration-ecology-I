import SphereTasks.Part6
import Mathlib.Analysis.Complex.Basic

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M601Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [inner_eq_sum_fin3, Fin.sum_univ_three]

private lemma parseval_perp (x : E) (hx : ‖x‖ = 1) :
    ∃ u₁ u₂ : E, ∀ y z : E,
      ⟪x, y⟫ * ⟪x, z⟫ + ⟪u₁, y⟫ * ⟪u₁, z⟫ + ⟪u₂, y⟫ * ⟪u₂, z⟫ = ⟪y, z⟫ := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq x
    rw [hx, one_pow, inner_fin3] at h
    linarith
  by_cases h01 : x 0 ^ 2 + x 1 ^ 2 = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx2 : x 2 ^ 2 = 1 := by linarith
    refine ⟨xyz 1 0 0, xyz 0 1 0, fun y z => ?_⟩
    simp only [inner_fin3, xyz0, xyz1, xyz2]
    rw [hx0, hx1]
    ring_nf
    rw [hx2]
    ring
  · have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨xyz (-x 1 / r) (x 0 / r) 0, xyz (-x 0 * x 2 / r) (-x 1 * x 2 / r) r, fun y z => ?_⟩
    simp only [inner_fin3, xyz0, xyz1, xyz2]
    field_simp [hr_pos.ne']
    ring_nf
    rw [hr_sq]
    ring_nf
    rw [show x 2 ^ 2 = 1 - x 0 ^ 2 - x 1 ^ 2 by linarith]
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
    ring

private lemma complex_pow_re_recurrence (z w : ℂ) (u v t : ℝ)
    (hre : (z * starRingEnd ℂ w).re = t - u * v)
    (hnsq : Complex.normSq (z * starRingEnd ℂ w) = (1 - u ^ 2) * (1 - v ^ 2)) :
    ∀ k : ℕ, projectedPower u v t k = ((z ^ k) * starRingEnd ℂ (w ^ k)).re := by
  let q := z * starRingEnd ℂ w
  have hmul : ∀ k : ℕ, (z ^ k) * starRingEnd ℂ (w ^ k) = q ^ k := by
    intro k
    rw [map_pow, ← mul_pow]
  have hrec : ∀ k : ℕ,
      projectedPower u v t k = (q ^ k).re := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [projectedPower]
    | one => simp [projectedPower, q, hre]
    | more k ih0 ih1 =>
      have hq2 : q ^ 2 = ((2 * q.re : ℝ) : ℂ) * q - ((Complex.normSq q : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [pow_two, Complex.normSq_apply]
          ring
        · simp [pow_two]
          ring
      have hpow : q ^ (k + 2) = ((2 * q.re : ℝ) : ℂ) * q ^ (k + 1) - ((Complex.normSq q : ℝ) : ℂ) * q ^ k := by
        calc q ^ (k + 2) = q ^ 2 * q ^ k := by ring
          _ = (((2 * q.re : ℝ) : ℂ) * q - ((Complex.normSq q : ℝ) : ℂ)) * q ^ k := by rw [hq2]
          _ = ((2 * q.re : ℝ) : ℂ) * q ^ (k + 1) - ((Complex.normSq q : ℝ) : ℂ) * q ^ k := by ring
      have hre_step : (q ^ (k + 2)).re = 2 * q.re * (q ^ (k + 1)).re - Complex.normSq q * (q ^ k).re := by
        rw [hpow, Complex.sub_re, Complex.mul_re, Complex.mul_re]
        simp
      rw [projectedPower, ih0, ih1, hre_step, hre, hnsq]
  intro k
  rw [hmul k, hrec k]

end M601Work
open M601Work

theorem verifiedM601 : M601 := by
  intro n m k X i F hX hF
  obtain ⟨u₁, u₂, hP⟩ := parseval_perp (X i) (hX i)
  let Z : Fin n → ℂ := fun j => ⟨⟪u₁, X j⟫, ⟪u₂, X j⟫⟩
  have hproj (j l : Fin n) :
      projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k =
        ((Z j ^ k) * starRingEnd ℂ (Z l ^ k)).re := by
    apply complex_pow_re_recurrence
    · have hp := hP (X j) (X l)
      simp only [Z, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linarith
    · have hpj := hP (X j) (X j)
      have hpl := hP (X l) (X l)
      rw [real_inner_self_eq_norm_sq, hX j, one_pow] at hpj
      rw [real_inner_self_eq_norm_sq, hX l, one_pow] at hpl
      rw [Complex.normSq_mul, Complex.normSq_conj]
      simp only [Z, Complex.normSq_apply]
      nlinarith
  have hsplit (j l : Fin n) :
      ((Z j ^ k) * starRingEnd ℂ (Z l ^ k)).re =
        (Z j ^ k).re * (Z l ^ k).re + (Z j ^ k).im * (Z l ^ k).im := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  let wr : Fin m → ℝ := fun a => ∑ j : Fin n, ⟪X i, X j⟫ ^ a.val * (Z j ^ k).re
  let wi : Fin m → ℝ := fun a => ∑ j : Fin n, ⟪X i, X j⟫ ^ a.val * (Z j ^ k).im
  have hsum :
      ∑ j : Fin n, ∑ l : Fin n, ∑ a : Fin m, ∑ b : Fin m,
        F a b * ⟪X i, X j⟫ ^ a.val * ⟪X i, X l⟫ ^ b.val *
          projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k =
      (∑ a : Fin m, ∑ b : Fin m, F a b * wr a * wr b) +
      (∑ a : Fin m, ∑ b : Fin m, F a b * wi a * wi b) := by
    simp_rw [hproj, hsplit, mul_add]
    simp only [Finset.sum_add_distrib]
    congr 1
    · trans ∑ j : Fin n, ∑ a : Fin m, ∑ l : Fin n, ∑ b : Fin m,
          F a b * ⟪X i, X j⟫ ^ a.val * ⟪X i, X l⟫ ^ b.val * ((Z j ^ k).re * (Z l ^ k).re)
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ j : Fin n, ∑ b : Fin m, ∑ l : Fin n,
          F a b * ⟪X i, X j⟫ ^ a.val * ⟪X i, X l⟫ ^ b.val * ((Z j ^ k).re * (Z l ^ k).re)
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hrow :
          F a b * wr a * wr b =
            ∑ j : Fin n, ∑ l : Fin n,
              F a b * ⟪X i, X j⟫ ^ a.val * ⟪X i, X l⟫ ^ b.val * ((Z j ^ k).re * (Z l ^ k).re) := by
        dsimp only [wr]
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      exact hrow.symm
    · trans ∑ j : Fin n, ∑ a : Fin m, ∑ l : Fin n, ∑ b : Fin m,
          F a b * ⟪X i, X j⟫ ^ a.val * ⟪X i, X l⟫ ^ b.val * ((Z j ^ k).im * (Z l ^ k).im)
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ j : Fin n, ∑ b : Fin m, ∑ l : Fin n,
          F a b * ⟪X i, X j⟫ ^ a.val * ⟪X i, X l⟫ ^ b.val * ((Z j ^ k).im * (Z l ^ k).im)
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hrow :
          F a b * wi a * wi b =
            ∑ j : Fin n, ∑ l : Fin n,
              F a b * ⟪X i, X j⟫ ^ a.val * ⟪X i, X l⟫ ^ b.val * ((Z j ^ k).im * (Z l ^ k).im) := by
        dsimp only [wi]
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      exact hrow.symm
  rw [hsum]
  exact add_nonneg (hF wr) (hF wi)

end Sphere.Proofs
