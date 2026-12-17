import SphereTasks.Part1B
import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M312Work

/-- Restore both orders of every off-diagonal pair and the seven diagonal terms. -/
private lemma orderedCube (X : Points 7) (hu : UnitPoints X) :
    cubeNorm X = 2 * moment X 3 + 7 := by
  let g (i j : Fin 7) := if i < j then dGram X i j ^ 3 else 0
  have split (i j : Fin 7) :
      dGram X i j ^ 3 = g i j + g j i + (if i = j then 1 else 0) := by
    rcases lt_trichotomy i j with lt | eq | gt
    · simp [g, lt, lt.ne, lt.not_gt]
    · subst j
      simp [g, dGram, hu i]
    · simp [g, gt, gt.ne', gt.not_gt, dGram, real_inner_comm (X i) (X j)]
  have half : (∑ i, ∑ j, g i j) = moment X 3 := by
    simp only [moment, Energy, dot, Finset.sum_filter, g, dGram]
  have rev : (∑ i, ∑ j, g j i) = moment X 3 := by rw [Finset.sum_comm, half]
  unfold cubeNorm
  simp_rw [split, Finset.sum_add_distrib]
  rw [half, rev]
  simp [two_mul]

private lemma positiveCube (hM121 : M121) (X : Points 7) (hu : UnitPoints X)
    (h : ¬thirdZero X) : 0 < cubeNorm X := by
  have ht : cubeNorm X = tensorSq X 3 := by
    rw [orderedCube X hu, hM121 7 3 X hu]
    norm_num
  unfold thirdZero at h
  simp only [not_forall] at h
  obtain ⟨a, b, c, hc⟩ := h
  rw [ht]
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨![a,b,c], Finset.mem_univ _, sq_pos_of_ne_zero ?_⟩
  simpa [Fin.prod_univ_three] using hc

end M312Work
open M312Work

theorem verifiedM312 (hM303 : M303) (hM305 : M305) (hM306 : M306) (hM311 : M311) (hM121 : M121) : M312 := by
  have noThird (X : Points 7) (hd : design7 X) : ¬thirdZero X := by
    intro h
    have hs := hM305 7 (Or.inl rfl) X hd.1 hd.2 h (Or.inl rfl)
    exact absurd (hM306 7 (Or.inl rfl) X hd.1 hd.2 h hs).1 (by decide)
  intro X hX
  obtain ⟨Y, hY, hdual, _⟩ := (hM303 X hX).2.2
  refine ⟨noThird X hX, positiveCube hM121 X hX.1 (noThird X hX), ?_⟩
  rw [← (hM311 X Y hX hY hdual).1]
  exact lt_add_of_pos_right _ (positiveCube hM121 Y hY.1 (noThird Y hY))

end Sphere.Proofs
