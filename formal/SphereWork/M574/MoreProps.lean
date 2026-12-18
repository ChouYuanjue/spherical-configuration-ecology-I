import SphereWork.M574.Comparability
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology NNReal
open Filter Set Sphere
namespace Sphere.Work.M574
namespace ParityAlg
open Sphere.Tasks

lemma sqrt_paritySq_eq_div {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    Real.sqrt (paritySq X k a) = parityMean X k a / Real.sqrt (parityDen X k) := by
  have hmean := parityMean_bounds_of_nearCube hr hr' h k a
  have hmean_pos : 0 < parityMean X k a := by linarith
  have hden_pos := parityDen_pos_of_nearCube hr hr' h k
  have hsq : (parityMean X k a / Real.sqrt (parityDen X k)) ^ 2 = paritySq X k a := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hden_pos), paritySq_eq]
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

lemma paritySq_lower_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    (1 / 25 : ℝ) ≤ paritySq X k a := by
  have hb := parityMean_bounds_of_nearCube hr hr' h k a
  have hmean_pos : 0 < parityMean X k a := by linarith
  have hden_pos := parityDen_pos_of_nearCube hr hr' h k
  have hm_low : (8 / 5 : ℝ) ^ 2 ≤ (parityMean X k a) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hb.1]) 2
  have hden_ub : parityDen X k ≤ 3 * (22 / 5 : ℝ) ^ 2 := by
    unfold parityDen
    calc ∑ b : Fin 3, (parityMean X k b) ^ 2
        ≤ ∑ _b : Fin 3, (22 / 5 : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro b _
          have hbb := parityMean_bounds_of_nearCube hr hr' h k b
          have hbpos : 0 < parityMean X k b := by linarith [hbb.1]
          exact pow_le_pow_left₀ (le_of_lt hbpos) (le_of_lt hbb.2) 2
      _ = 3 * (22 / 5 : ℝ) ^ 2 := by norm_num
  rw [paritySq_eq, le_div_iff₀ hden_pos]
  nlinarith

lemma paritySq_upper_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    paritySq X k a ≤ 23 / 25 := by
  have hden_pos := parityDen_pos_of_nearCube hr hr' h k
  have hsum := sum_paritySq X k (ne_of_gt hden_pos)
  have hsum' : paritySq X k a + ∑ b ∈ Finset.univ.erase a, paritySq X k b = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have hcard : (Finset.univ.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
  have hlow_other : (2 / 25 : ℝ) ≤ ∑ b ∈ Finset.univ.erase a, paritySq X k b := by
    calc (2 / 25 : ℝ) = ∑ _b ∈ Finset.univ.erase a, (1 / 25 : ℝ) := by
          rw [Finset.sum_const, hcard]
          norm_num
      _ ≤ ∑ b ∈ Finset.univ.erase a, paritySq X k b := by
          apply Finset.sum_le_sum
          intro b _
          exact paritySq_lower_of_nearCube hr hr' h k b
  linarith

lemma paritySq_bounds_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    (1 / 25 : ℝ) ≤ paritySq X k a ∧ paritySq X k a ≤ 23 / 25 :=
  ⟨paritySq_lower_of_nearCube hr hr' h k a, paritySq_upper_of_nearCube hr hr' h k a⟩

lemma exists_nearCube_parityProjection :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Points 8) (r : ℝ), 0 < r → r ≤ 1 / 20 →
      dist X cubeRep < r → nearCube (parityProjection X) (C * r) := by
  obtain ⟨K, hK0, hK⟩ := exists_dist_parityProjection_cubeRep_le
  refine ⟨K + 1, by linarith, ?_⟩
  intro X r hr0 hr hdist
  have hle20 : dist X cubeRep ≤ 1 / 20 := le_of_lt (lt_of_lt_of_le hdist hr)
  have hP := hK X hle20
  have hlt : dist (parityProjection X) cubeRep < (K + 1) * r := by
    by_cases hKzero : K = 0
    · rw [hKzero] at hP ⊢
      have hnon : 0 ≤ dist (parityProjection X) cubeRep := dist_nonneg
      have hzero : dist (parityProjection X) cubeRep = 0 := le_antisymm (by simpa using hP) hnon
      rw [hzero]
      nlinarith [hr0]
    · have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hKzero)
      have h1 : K * dist X cubeRep < K * r := mul_lt_mul_of_pos_left hdist hKpos
      have h2 : K * r < (K + 1) * r := by nlinarith [hr0]
      linarith
  exact ⟨cubeSection_parityProjection X, hlt⟩

end ParityAlg
end Sphere.Work.M574
