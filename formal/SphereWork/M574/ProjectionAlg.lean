import SphereWork.M574.ParityAlg
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
namespace ParityAlg
open Sphere Sphere.Tasks

lemma parityProjection_apply (X : Points 8) (i : Fin 8) (a : Fin 3) :
    parityProjection X i a =
      cubeSigns i a * Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) := by
  fin_cases a <;> simp [parityProjection, xyz]

lemma ite_group_eq (k : Fin 2) (j : Fin 4) :
    (if (4 * k.val + j.val) < 4 then (0 : Fin 2) else 1) = k := by
  fin_cases k <;> fin_cases j <;> decide

lemma parityMean_parityProjection (X : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (parityProjection X) k a = 4 * Real.sqrt (paritySq X k a) := by
  unfold parityMean
  calc ∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
        ringShift (parityProjection X) k j a
      = ∑ _j : Fin 4, Real.sqrt (paritySq X k a) := by
        apply Finset.sum_congr rfl
        intro j _
        have hri : ringShift (parityProjection X) k j a =
            parityProjection X ⟨4 * k.val + j.val, by omega⟩ a := rfl
        rw [hri, parityProjection_apply]
        have hite : (if (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 then
            (0 : Fin 2) else 1) = k := ite_group_eq k j
        rw [hite]
        calc cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
              (cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * Real.sqrt (paritySq X k a))
            = (cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
                cubeSigns ⟨4 * k.val + j.val, by omega⟩ a) * Real.sqrt (paritySq X k a) := by
                ring
          _ = Real.sqrt (paritySq X k a) := by rw [cubeSigns_sq, one_mul]
    _ = 4 * Real.sqrt (paritySq X k a) := by simp

lemma parityDen_parityProjection (X : Points 8) (k : Fin 2) (h : parityDen X k ≠ 0) :
    parityDen (parityProjection X) k = 16 := by
  unfold parityDen
  simp only [parityMean_parityProjection]
  have hsum := sum_paritySq X k h
  calc ∑ b : Fin 3, (4 * Real.sqrt (paritySq X k b)) ^ 2
      = ∑ b : Fin 3, 16 * paritySq X k b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [mul_pow, Real.sq_sqrt (paritySq_nonneg X k b)]
        ring
    _ = 16 * ∑ b : Fin 3, paritySq X k b := by rw [Finset.mul_sum]
    _ = 16 := by rw [hsum]; norm_num

lemma paritySq_parityProjection (X : Points 8) (k : Fin 2) (h : parityDen X k ≠ 0) (a : Fin 3) :
    paritySq (parityProjection X) k a = paritySq X k a := by
  rw [paritySq_eq, parityMean_parityProjection, parityDen_parityProjection X k h]
  rw [mul_pow, Real.sq_sqrt (paritySq_nonneg X k a)]
  field_simp
  ring

lemma parityProjection_idempotent (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) : parityProjection (parityProjection X) = parityProjection X := by
  funext i
  apply PiLp.ext
  intro a
  rw [parityProjection_apply, parityProjection_apply]
  by_cases h : i.val < 4
  · simp only [h, ite_true]
    rw [paritySq_parityProjection X 0 h0 a]
  · simp only [h, ite_false]
    rw [paritySq_parityProjection X 1 h1 a]

lemma cubeA_parityProjection (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) : cubeA (parityProjection X) = cubeA X := by
  funext a
  simp only [cubeA, paritySq_parityProjection X 0 h0 a, paritySq_parityProjection X 1 h1 a]

lemma cubeD_parityProjection (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) : cubeD (parityProjection X) = cubeD X := by
  funext a
  simp only [cubeD, paritySq_parityProjection X 0 h0 a, paritySq_parityProjection X 1 h1 a]

lemma cubeSection_parityProjection (X : Points 8) : cubeSection (parityProjection X) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_eight, parityProjection_apply, cubeSigns]

lemma centered_parityProjection (X : Points 8) : Centered (parityProjection X) := by
  apply PiLp.ext
  intro a
  change (∑ i : Fin 8, parityProjection X i a) = 0
  fin_cases a <;> simp [Fin.sum_univ_eight, parityProjection_apply, cubeSigns]

lemma norm_parityProjection_apply (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) (i : Fin 8) : ‖parityProjection X i‖ = 1 := by
  have hsq : ‖parityProjection X i‖ ^ 2 = 1 := by
    have hsum : ∑ a : Fin 3, parityProjection X i a * parityProjection X i a = 1 := by
      by_cases h : i.val < 4
      · have hsum1 := sum_paritySq X 0 h0
        rw [← hsum1]
        apply Finset.sum_congr rfl
        intro a _
        rw [parityProjection_apply]
        simp only [h, ite_true]
        rw [mul_mul_mul_comm, cubeSigns_sq, one_mul, Real.mul_self_sqrt (paritySq_nonneg X 0 a)]
      · have hsum1 := sum_paritySq X 1 h1
        rw [← hsum1]
        apply Finset.sum_congr rfl
        intro a _
        rw [parityProjection_apply]
        simp only [h, ite_false]
        rw [mul_mul_mul_comm, cubeSigns_sq, one_mul, Real.mul_self_sqrt (paritySq_nonneg X 1 a)]
    calc ‖parityProjection X i‖ ^ 2 = ⟪parityProjection X i, parityProjection X i⟫ := by
          rw [real_inner_self_eq_norm_sq]
      _ = ∑ a : Fin 3, parityProjection X i a * parityProjection X i a := by
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      _ = 1 := hsum
  have hnonneg : 0 ≤ ‖parityProjection X i‖ := norm_nonneg _
  nlinarith

lemma unitPoints_parityProjection (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) : UnitPoints (parityProjection X) :=
  fun i => norm_parityProjection_apply X h0 h1 i

end ParityAlg
end Sphere.Work.M574
