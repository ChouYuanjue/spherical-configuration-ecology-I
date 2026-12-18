import SphereWork.M574.ProjectionAlg
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set Sphere
namespace Sphere.Work.M574
namespace ParityAlg
open Sphere.Tasks

lemma parityMean_cubeRep (k : Fin 2) (a : Fin 3) :
    parityMean cubeRep k a = 4 / Real.sqrt 3 := by
  unfold parityMean
  have hrew : ∀ j : Fin 4,
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
        ringShift cubeRep k j a = 1 / Real.sqrt 3 := by
    intro j
    have hri : ringShift cubeRep k j a =
        cubeRep ⟨4 * k.val + j.val, by omega⟩ a := rfl
    rw [hri, cubeRep_apply]
    have hs := cubeSigns_sq ⟨4 * k.val + j.val, by omega⟩ a
    calc cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
          ((1 / Real.sqrt 3) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a)
        = (1 / Real.sqrt 3) *
            (cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
              cubeSigns ⟨4 * k.val + j.val, by omega⟩ a) := by ring
      _ = 1 / Real.sqrt 3 := by rw [hs, mul_one]
  calc ∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
        ringShift cubeRep k j a
      = ∑ _j : Fin 4, (1 / Real.sqrt 3) := by
        apply Finset.sum_congr rfl; intro j _; exact hrew j
    _ = 4 / Real.sqrt 3 := by simp; ring

lemma parityDen_cubeRep (k : Fin 2) : parityDen cubeRep k = 16 := by
  unfold parityDen
  simp only [parityMean_cubeRep]
  have hsq : (4 / Real.sqrt 3) ^ 2 = 16 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [hsq]
  norm_num

lemma paritySq_cubeRep (k : Fin 2) (a : Fin 3) : paritySq cubeRep k a = 1 / 3 := by
  rw [paritySq_eq, parityMean_cubeRep, parityDen_cubeRep]
  have hsq : (4 / Real.sqrt 3) ^ 2 = 16 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq]
  norm_num

lemma sqrt_one_third : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
  have hsq : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [← hsq, Real.sqrt_sq (by positivity)]

lemma cubeA_cubeRep : cubeA cubeRep = 0 := by
  funext a
  simp [cubeA, paritySq_cubeRep]
  norm_num

lemma cubeD_cubeRep : cubeD cubeRep = 0 := by
  funext a
  simp [cubeD, paritySq_cubeRep]

lemma parityProjection_cubeRep : parityProjection cubeRep = cubeRep := by
  funext i
  apply PiLp.ext
  intro a
  rw [parityProjection_apply]
  by_cases h : i.val < 4
  · simp only [h, ite_true, paritySq_cubeRep, sqrt_one_third]
    rw [cubeRep_apply]
    ring
  · simp only [h, ite_false, paritySq_cubeRep, sqrt_one_third]
    rw [cubeRep_apply]
    ring

end ParityAlg
end Sphere.Work.M574
