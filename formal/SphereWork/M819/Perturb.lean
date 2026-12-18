import SphereWork.M819.Analysis

noncomputable section
open Filter Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

set_option maxHeartbeats 1000000

lemma secondVar_smul {n : ℕ} (f : ℝ → ℝ) (X v : Points n) (c : ℝ) :
    secondVar f X (c • v) = c ^ 2 * secondVar f X v := by
  unfold secondVar edgeD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Continuity of the second variation in the velocity. -/
lemma continuous_secondVar_comp {n : ℕ} (f : ℝ → ℝ) (X : Points n)
    (L : Vec 13 →ₗ[ℝ] Points n) :
    Continuous fun w : Vec 13 => secondVar f X (L w) := by
  let Lc : Vec 13 →L[ℝ] Points n := L.toContinuousLinearMap
  have hL : ∀ w : Vec 13, L w = Lc w := fun w => rfl
  unfold secondVar edgeD
  simp only [hL]
  fun_prop

/-- If the two potentials have close derivatives of order `≤ 2` on `[-1, 1/2]`
and all inner products of `X` lie in that interval, then their second
variations differ by at most a uniform multiple of `δ * ‖v‖²`. -/
lemma abs_secondVar_sub_le {X : Points 8} (hX : Configuration X)
    (hinner : ∀ i j : Fin 8, i < j → -1 ≤ ⟪X i, X j⟫ ∧ ⟪X i, X j⟫ ≤ 1 / 2)
    {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ k : ℕ, k ≤ 2 → ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2),
      |iteratedDeriv k g t - iteratedDeriv k f t| < δ)
    (v : Points 8) :
    |secondVar g X v - secondVar f X v| ≤ 512 * δ * ‖v‖ ^ 2 := by
  have hM : ∀ i : Fin 8, ‖v i‖ ≤ ‖v‖ := fun i => norm_le_pi_norm v i
  have hM0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hpair : ∀ i j : Fin 8, i < j →
      |(iteratedDeriv 2 g ⟪X i, X j⟫ - iteratedDeriv 2 f ⟪X i, X j⟫) *
          (edgeD X v i j) ^ 2 +
        (deriv g ⟪X i, X j⟫ - deriv f ⟪X i, X j⟫) *
          (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))| ≤
      8 * δ * ‖v‖ ^ 2 := by
    intro i j hij
    have hijmem : ⟪X i, X j⟫ ∈ Set.Icc (-1 : ℝ) (1 / 2) := hinner i j hij
    have hd2 : |iteratedDeriv 2 g ⟪X i, X j⟫ - iteratedDeriv 2 f ⟪X i, X j⟫| < δ :=
      hg 2 (by norm_num) _ hijmem
    have hd1 : |deriv g ⟪X i, X j⟫ - deriv f ⟪X i, X j⟫| < δ := by
      have := hg 1 (by norm_num) _ hijmem
      simpa [iteratedDeriv_one] using this
    have ht_le : |⟪X i, X j⟫| ≤ 1 := by
      have := hijmem; rw [Set.mem_Icc] at this
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hvi : ‖v i‖ ≤ ‖v‖ := hM i
    have hvj : ‖v j‖ ≤ ‖v‖ := hM j
    have hedge : |edgeD X v i j| ≤ 2 * ‖v‖ := by
      unfold edgeD
      have h1 : |⟪v i, X j⟫| ≤ ‖v‖ := by
        calc |⟪v i, X j⟫| ≤ ‖v i‖ * ‖X j‖ := abs_real_inner_le_norm _ _
          _ = ‖v i‖ := by rw [hX.2 j, mul_one]
          _ ≤ ‖v‖ := hvi
      have h2 : |⟪X i, v j⟫| ≤ ‖v‖ := by
        calc |⟪X i, v j⟫| ≤ ‖X i‖ * ‖v j‖ := abs_real_inner_le_norm _ _
          _ = ‖v j‖ := by rw [hX.2 i, one_mul]
          _ ≤ ‖v‖ := hvj
      calc |⟪v i, X j⟫ + ⟪X i, v j⟫| ≤ |⟪v i, X j⟫| + |⟪X i, v j⟫| := abs_add_le _ _
        _ ≤ ‖v‖ + ‖v‖ := add_le_add h1 h2
        _ = 2 * ‖v‖ := by ring
    have hinner_vv : |⟪v i, v j⟫| ≤ ‖v‖ ^ 2 := by
      have := abs_real_inner_le_norm (v i) (v j)
      have hsq : ‖v i‖ * ‖v j‖ ≤ ‖v‖ ^ 2 := by
        have := mul_le_mul hvi hvj (norm_nonneg (v j)) hM0
        simpa [sq] using this
      linarith [this]
    have hnorm_sq : ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have := mul_le_mul hvi hvi (norm_nonneg (v i)) hM0
      simpa [sq] using this
    have hnorm_sq_j : ‖v j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have := mul_le_mul hvj hvj (norm_nonneg (v j)) hM0
      simpa [sq] using this
    have hcoef : |2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)| ≤ 4 * ‖v‖ ^ 2 := by
      calc |2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)|
          ≤ |2 * ⟪v i, v j⟫| + |⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)| :=
            abs_sub _ _
        _ ≤ 2 * ‖v‖ ^ 2 + 1 * (2 * ‖v‖ ^ 2) := by
            apply add_le_add
            · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
              nlinarith
            · rw [abs_mul]
              have hsum_sq : ‖v i‖ ^ 2 + ‖v j‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by linarith
              have hsum_nonneg : 0 ≤ ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by positivity
              have habs_sum : |‖v i‖ ^ 2 + ‖v j‖ ^ 2| = ‖v i‖ ^ 2 + ‖v j‖ ^ 2 :=
                abs_of_nonneg hsum_nonneg
              rw [habs_sum]
              exact (mul_le_mul ht_le hsum_sq hsum_nonneg zero_le_one).trans_eq (by ring)
        _ = 4 * ‖v‖ ^ 2 := by ring
    have hA : |iteratedDeriv 2 g ⟪X i, X j⟫ - iteratedDeriv 2 f ⟪X i, X j⟫| ≤ δ :=
      le_of_lt hd2
    have hB : |deriv g ⟪X i, X j⟫ - deriv f ⟪X i, X j⟫| ≤ δ := le_of_lt hd1
    calc |(iteratedDeriv 2 g ⟪X i, X j⟫ - iteratedDeriv 2 f ⟪X i, X j⟫) *
            (edgeD X v i j) ^ 2 +
          (deriv g ⟪X i, X j⟫ - deriv f ⟪X i, X j⟫) *
            (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))|
        ≤ |(iteratedDeriv 2 g ⟪X i, X j⟫ - iteratedDeriv 2 f ⟪X i, X j⟫) *
            (edgeD X v i j) ^ 2| +
          |(deriv g ⟪X i, X j⟫ - deriv f ⟪X i, X j⟫) *
            (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))| := abs_add_le _ _
      _ ≤ δ * (2 * ‖v‖) ^ 2 + δ * (4 * ‖v‖ ^ 2) := by
          apply add_le_add
          · rw [abs_mul, abs_pow]
            exact mul_le_mul hA (by
              have := pow_le_pow_left₀ (abs_nonneg (edgeD X v i j)) hedge 2
              simpa [sq_abs] using this) (sq_nonneg _) hδ
          · rw [abs_mul]
            exact mul_le_mul hB hcoef (abs_nonneg _) hδ
      _ = 8 * δ * ‖v‖ ^ 2 := by ring
  unfold secondVar
  have hsplit : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        (iteratedDeriv 2 g ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
          deriv g ⟪X i, X j⟫ *
            (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))) -
      (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
          deriv f ⟪X i, X j⟫ *
            (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))) =
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
      ((iteratedDeriv 2 g ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
        deriv g ⟪X i, X j⟫ *
          (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) -
       (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
        deriv f ⟪X i, X j⟫ *
          (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hsplit]
  have hsum_abs : |∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
      ((iteratedDeriv 2 g ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
        deriv g ⟪X i, X j⟫ *
          (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) -
       (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
        deriv f ⟪X i, X j⟫ *
          (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))))| ≤
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        (8 * δ * ‖v‖ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have h := hpair i j hij
    convert h using 1
    ring
  have hbound : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        (8 * δ * ‖v‖ ^ 2)) ≤ 512 * δ * ‖v‖ ^ 2 := by
    have h1 : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        (8 * δ * ‖v‖ ^ 2)) ≤
        ∑ i : Fin 8, ∑ _j : Fin 8, (8 * δ * ‖v‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (8 * δ * ‖v‖ ^ 2)
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin 8)), (8 * δ * ‖v‖ ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = ∑ _j : Fin 8, (8 * δ * ‖v‖ ^ 2) := rfl
    calc (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
          (8 * δ * ‖v‖ ^ 2))
        ≤ ∑ i : Fin 8, ∑ _j : Fin 8, (8 * δ * ‖v‖ ^ 2) := h1
      _ = 64 * (8 * δ * ‖v‖ ^ 2) := by simp [sq]; ring
      _ = 512 * δ * ‖v‖ ^ 2 := by ring
  exact hsum_abs.trans hbound

end Sphere.Proofs.M819Work
