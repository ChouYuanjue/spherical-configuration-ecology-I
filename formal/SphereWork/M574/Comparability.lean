import SphereWork.M574.Smooth
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology NNReal
open Filter Set Sphere
namespace Sphere.Work.M574
namespace ParityAlg
open Sphere.Tasks

lemma norm_sq_eq_sum_coord (x : E) : ‖x‖ ^ 2 = ∑ a : Fin 3, (x a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

lemma sq_abs_eq (x : ℝ) : x ^ 2 = |x| ^ 2 := by
  rw [sq_abs]

lemma paritySq_zero_eq (X : Points 8) (a : Fin 3) :
    paritySq X 0 a = 1 / 3 + (cubeA X a + cubeD X a) / 2 := by
  simp only [cubeA, cubeD]
  ring

lemma paritySq_one_eq (X : Points 8) (a : Fin 3) :
    paritySq X 1 a = 1 / 3 + (cubeA X a - cubeD X a) / 2 := by
  simp only [cubeA, cubeD]
  ring

lemma abs_sqrt_sub_one_div_sqrt_three_le (p : ℝ) (hp : 0 ≤ p) :
    |Real.sqrt p - 1 / Real.sqrt 3| ≤ Real.sqrt 3 * |p - 1 / 3| := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hden : 0 < Real.sqrt p + 1 / Real.sqrt 3 := by positivity
  have hmul : (Real.sqrt p - 1 / Real.sqrt 3) *
      (Real.sqrt p + 1 / Real.sqrt 3) = p - 1 / 3 := by
    calc (Real.sqrt p - 1 / Real.sqrt 3) * (Real.sqrt p + 1 / Real.sqrt 3)
        = (Real.sqrt p) ^ 2 - (1 / Real.sqrt 3) ^ 2 := by ring
      _ = p - 1 / 3 := by
          rw [Real.sq_sqrt hp, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hprod : |Real.sqrt p - 1 / Real.sqrt 3| * (1 / Real.sqrt 3) ≤ |p - 1 / 3| := by
    rw [← hmul, abs_mul, abs_of_pos hden]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith
  calc |Real.sqrt p - 1 / Real.sqrt 3|
      = Real.sqrt 3 * (|Real.sqrt p - 1 / Real.sqrt 3| * (1 / Real.sqrt 3)) := by
        field_simp [hs.ne']
    _ ≤ Real.sqrt 3 * |p - 1 / 3| := mul_le_mul_of_nonneg_left hprod hs.le

lemma abs_paritySq_sub_one_third_le (X : Points 8) (k : Fin 2) (a : Fin 3) :
    |paritySq X k a - 1 / 3| ≤ ‖cubeA X‖ + ‖cubeD X‖ := by
  have hA : |cubeA X a| ≤ ‖cubeA X‖ := norm_le_pi_norm (cubeA X) a
  have hD : |cubeD X a| ≤ ‖cubeD X‖ := norm_le_pi_norm (cubeD X) a
  have hS : 0 ≤ ‖cubeA X‖ + ‖cubeD X‖ := by positivity
  fin_cases k
  · have hp : paritySq X 0 a - 1 / 3 = (cubeA X a + cubeD X a) / 2 := by
      rw [paritySq_zero_eq]; ring
    have habs : |cubeA X a + cubeD X a| ≤ |cubeA X a| + |cubeD X a| := abs_add_le _ _
    calc |paritySq X 0 a - 1 / 3| = |cubeA X a + cubeD X a| / 2 := by
          rw [hp, abs_div]; norm_num
      _ ≤ (|cubeA X a| + |cubeD X a|) / 2 := by linarith
      _ ≤ (‖cubeA X‖ + ‖cubeD X‖) / 2 := by linarith
      _ ≤ ‖cubeA X‖ + ‖cubeD X‖ := by linarith
  · have hp : paritySq X 1 a - 1 / 3 = (cubeA X a - cubeD X a) / 2 := by
      rw [paritySq_one_eq]; ring
    have habs : |cubeA X a - cubeD X a| ≤ |cubeA X a| + |cubeD X a| := by
      have h := abs_add_le (cubeA X a) (-cubeD X a)
      simpa [sub_eq_add_neg, abs_neg] using h
    calc |paritySq X 1 a - 1 / 3| = |cubeA X a - cubeD X a| / 2 := by
          rw [hp, abs_div]; norm_num
      _ ≤ (|cubeA X a| + |cubeD X a|) / 2 := by linarith
      _ ≤ (‖cubeA X‖ + ‖cubeD X‖) / 2 := by linarith
      _ ≤ ‖cubeA X‖ + ‖cubeD X‖ := by linarith

lemma dist_parityProjection_cubeRep_le (X : Points 8) :
    dist (parityProjection X) cubeRep ≤ 3 * (‖cubeA X‖ + ‖cubeD X‖) := by
  set S : ℝ := ‖cubeA X‖ + ‖cubeD X‖ with hS
  have hSnonneg : 0 ≤ S := by rw [hS]; positivity
  rw [dist_pi_le_iff (by positivity : 0 ≤ 3 * S)]
  intro i
  rw [dist_eq_norm]
  have hsq : ‖parityProjection X i - cubeRep i‖ ^ 2 ≤ (3 * S) ^ 2 := by
    rw [norm_sq_eq_sum_coord]
    calc ∑ a : Fin 3, ((parityProjection X i - cubeRep i) a) ^ 2
        ≤ ∑ _a : Fin 3, 3 * S ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          have hbound := abs_paritySq_sub_one_third_le X (if i.val < 4 then 0 else 1) a
          have hsqrt := abs_sqrt_sub_one_div_sqrt_three_le
            (paritySq X (if i.val < 4 then 0 else 1) a)
            (paritySq_nonneg X (if i.val < 4 then 0 else 1) a)
          have hcoord : parityProjection X i a - cubeRep i a =
              cubeSigns i a * (Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) -
                1 / Real.sqrt 3) := by
            rw [parityProjection_apply, cubeRep_apply]
            ring
          have habs : |parityProjection X i a - cubeRep i a| =
              |Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) -
                1 / Real.sqrt 3| := by
            rw [hcoord, abs_mul, cubeSigns_abs, one_mul]
          have hle : |parityProjection X i a - cubeRep i a| ≤ Real.sqrt 3 * S := by
            rw [habs]
            calc |Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) - 1 / Real.sqrt 3|
                ≤ Real.sqrt 3 * |paritySq X (if i.val < 4 then 0 else 1) a - 1 / 3| := hsqrt
              _ ≤ Real.sqrt 3 * S := by
                  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 3)
                  simpa [hS] using hbound
          have hx : ((parityProjection X i - cubeRep i) a) ^ 2 =
              |parityProjection X i a - cubeRep i a| ^ 2 := by
            rw [show (parityProjection X i - cubeRep i) a =
              parityProjection X i a - cubeRep i a by rfl]
            rw [sq_abs]
          rw [hx]
          have hsqle : |parityProjection X i a - cubeRep i a| ^ 2 ≤
              (Real.sqrt 3 * S) ^ 2 := by
            have h1 : 0 ≤ |parityProjection X i a - cubeRep i a| := abs_nonneg _
            have h2 : 0 ≤ Real.sqrt 3 * S := by positivity
            exact (sq_le_sq).mpr (by rw [abs_of_nonneg h1, abs_of_nonneg h2]; exact hle)
          calc |parityProjection X i a - cubeRep i a| ^ 2
              ≤ (Real.sqrt 3 * S) ^ 2 := hsqle
            _ = 3 * S ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ = (3 * S) ^ 2 := by norm_num [Fin.sum_univ_three]; ring
  have h3S : 0 ≤ 3 * S := by positivity
  have hnorm_nonneg : 0 ≤ ‖parityProjection X i - cubeRep i‖ := norm_nonneg _
  have habs := (sq_le_sq).mp hsq
  rw [abs_of_nonneg hnorm_nonneg, abs_of_nonneg h3S] at habs
  exact habs

lemma dist_cubeRep_le (X : Points 8) :
    dist X cubeRep ≤ dist X (parityProjection X) + 3 * (‖cubeA X‖ + ‖cubeD X‖) := by
  calc dist X cubeRep ≤ dist X (parityProjection X) + dist (parityProjection X) cubeRep :=
        dist_triangle _ _ _
    _ ≤ dist X (parityProjection X) + 3 * (‖cubeA X‖ + ‖cubeD X‖) := by
        gcongr
        exact dist_parityProjection_cubeRep_le X

lemma exists_cubeA_norm_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Points 8,
      dist X cubeRep ≤ 1 / 20 → ‖cubeA X‖ ≤ K * dist X cubeRep := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_cubeA
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro X hX
  have hX' : X ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; exact hX
  have hc : cubeRep ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; simp
  have h := hK.dist_le_mul X hX' cubeRep hc
  rw [cubeA_cubeRep, dist_zero_right] at h
  exact h

lemma exists_cubeD_norm_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Points 8,
      dist X cubeRep ≤ 1 / 20 → ‖cubeD X‖ ≤ K * dist X cubeRep := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_cubeD
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro X hX
  have hX' : X ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; exact hX
  have hc : cubeRep ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; simp
  have h := hK.dist_le_mul X hX' cubeRep hc
  rw [cubeD_cubeRep, dist_zero_right] at h
  exact h

lemma exists_dist_parityProjection_cubeRep_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Points 8,
      dist X cubeRep ≤ 1 / 20 →
        dist (parityProjection X) cubeRep ≤ K * dist X cubeRep := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_parityProjection
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro X hX
  have hX' : X ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; exact hX
  have hc : cubeRep ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; simp
  have h := hK.dist_le_mul X hX' cubeRep hc
  rwa [parityProjection_cubeRep] at h

lemma exists_upper_coord_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Points 8, dist X cubeRep ≤ 1 / 20 →
      ‖cubeA X‖ + ‖cubeD X‖ + dist X (parityProjection X) ≤ C * dist X cubeRep := by
  obtain ⟨KA, hKA0, hKA⟩ := exists_cubeA_norm_le
  obtain ⟨KD, hKD0, hKD⟩ := exists_cubeD_norm_le
  obtain ⟨KP, hKP0, hKP⟩ := exists_dist_parityProjection_cubeRep_le
  refine ⟨KA + KD + KP + 1, by linarith, ?_⟩
  intro X hX
  have hA := hKA X hX
  have hD := hKD X hX
  have hP := hKP X hX
  have hPX : dist X (parityProjection X) ≤
      dist X cubeRep + dist (parityProjection X) cubeRep := by
    calc dist X (parityProjection X) ≤ dist X cubeRep + dist cubeRep (parityProjection X) :=
          dist_triangle _ _ _
      _ = dist X cubeRep + dist (parityProjection X) cubeRep := by
          rw [dist_comm cubeRep (parityProjection X)]
  nlinarith [hA, hD, hP, hPX, dist_nonneg (x := X) (y := cubeRep)]

lemma coord_comparable :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : Points 8, dist X cubeRep ≤ 1 / 20 →
      (1 / 3) * dist X cubeRep ≤
          ‖cubeA X‖ + ‖cubeD X‖ + dist X (parityProjection X) ∧
        ‖cubeA X‖ + ‖cubeD X‖ + dist X (parityProjection X) ≤ C * dist X cubeRep := by
  obtain ⟨C, hC0, hC⟩ := exists_upper_coord_le
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro X hX
  constructor
  · have hlow := dist_cubeRep_le (X := X)
    have hlow2 : dist X cubeRep ≤
        3 * (‖cubeA X‖ + ‖cubeD X‖ + dist X (parityProjection X)) := by
      nlinarith [hlow, dist_nonneg (x := X) (y := parityProjection X)]
    nlinarith
  · have h := hC X hX
    have hle : C * dist X cubeRep ≤ max C 1 * dist X cubeRep :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (dist_nonneg)
    linarith

end ParityAlg
end Sphere.Work.M574
