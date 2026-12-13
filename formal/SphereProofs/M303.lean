import SphereTasks.Part1A
import SphereTasks.Part3
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

theorem verifiedM303 (hM301 : M301) (hM101 : M101) : M303 := by
  intro X ⟨hunit, hdes⟩
  let P : Fin 7 → Fin 7 → ℝ := fun i j => 3 / 7 * dGram X i j
  have hP : projCondition 7 P := (hM301 7 (by decide) P).mpr ⟨X, hunit, hdes, fun _ _ => rfl⟩
  obtain ⟨hsym, hidem, hrow, hdiag⟩ := hP
  let Q : Fin 7 → Fin 7 → ℝ := fun i j => (if i = j then 1 else 0) - 1 / 7 - P i j
  have hQ : projCondition 7 Q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [Q, hsym i j, eq_comm]
    · intro i j
      have hexp (k : Fin 7) :
          Q i k * Q k j =
            ((if i = k then (1 : ℝ) else 0) * Q k j) - (1 / 7 : ℝ) * (if k = j then 1 else 0) +
              (1 / 49 : ℝ) + (1 / 7 : ℝ) * P k j -
              (P i k * (if k = j then 1 else 0) - (1 / 7 : ℝ) * P i k - P i k * P k j) := by
        simp only [Q]
        ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      have hs1 : ∑ k : Fin 7, (if i = k then (1 : ℝ) else 0) * Q k j = Q i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · simp
      have hs2 : ∑ k : Fin 7, ((1 / 7 : ℝ) * if k = j then 1 else 0) = 1 / 7 := by simp
      have hs3 : ∑ _k : Fin 7, (1 / 49 : ℝ) = 1 / 7 := by norm_num
      have hs4 : ∑ k : Fin 7, (1 / 7 : ℝ) * P k j = 0 := by
        have hcol : ∑ k : Fin 7, P k j = 0 := by
          simpa [hsym] using hrow j
        rw [← Finset.mul_sum, hcol, mul_zero]
      have hs5 :
          ∑ k : Fin 7, (P i k * (if k = j then (1 : ℝ) else 0) - (1 / 7 : ℝ) * P i k - P i k * P k j) =
            0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have h5a : ∑ k : Fin 7, P i k * (if k = j then (1 : ℝ) else 0) = P i j := by simp
        have h5b : ∑ k : Fin 7, (1 / 7 : ℝ) * P i k = 0 := by
          rw [← Finset.mul_sum, hrow i, mul_zero]
        rw [h5a, h5b, hidem i j]
        ring
      rw [hs1, hs2, hs3, hs4, hs5]
      ring
    · intro i
      simp only [Q]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin 7, (if i = j then (1 : ℝ) else 0) = 1 := by simp
      have h2 : ∑ _j : Fin 7, (1 / 7 : ℝ) = 1 := by norm_num
      rw [h1, h2, hrow i]
      ring
    · intro i
      simp only [Q, ↓reduceIte, hdiag i]
      norm_num
  obtain ⟨Y, hY_unit, hY_des, hQY⟩ := (hM301 7 (by decide) Q).mp hQ
  have hdual : dual7 X Y := by
    intro i j hij
    have hq := hQY i j
    simp only [Q, P, hij, ↓reduceIte] at hq
    linarith
  have hmax_ne : ∀ i j : Fin 7, i ≠ j → dGram X i j ≤ 2 / 3 := by
    intro i j hij
    have hnorm : 0 ≤ ‖Y i + Y j‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hnorm
    have hi : ‖Y i‖ ^ 2 = 1 := by rw [hY_unit i, one_pow]
    have hj : ‖Y j‖ ^ 2 = 1 := by rw [hY_unit j, one_pow]
    have hd : inner ℝ (Y i) (Y j) = dGram Y i j := rfl
    rw [hi, hj, hd, hdual i j hij] at hnorm
    linarith
  have hinj : Function.Injective X := by
    intro i j hij
    by_contra hne
    have hle := hmax_ne i j hne
    unfold dGram at hle
    rw [hij, real_inner_self_eq_norm_sq, hunit j, one_pow] at hle
    linarith
  refine ⟨⟨hinj, hunit⟩, fun i j hij => hmax_ne i j hij.ne, Y, ⟨hY_unit, hY_des⟩, hdual, ?_⟩
  intro Z ⟨hZ_unit, _⟩ hYZ
  have hgram : ∀ i j : Fin 7, ⟪Z i, Z j⟫ = ⟪X i, X j⟫ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hZ_unit i, hunit i]
    · change dGram Z i j = dGram X i j
      rw [hYZ i j hij, hdual i j hij]
      ring
  exact (hM101 7 Z X).1.mpr ⟨Equiv.refl (Fin 7), fun i j => hgram i j⟩

end Sphere.Proofs
