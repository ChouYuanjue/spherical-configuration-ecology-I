import SphereTasks.Part1B

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem frame_inner (X : Points 4) (u : Vec 4) (a b : E) :
    ⟪weightedFrame X u a,b⟫ = ∑ i, u i * ⟪X i,a⟫ * ⟪X i,b⟫ := by
  simp only [weightedFrame, sum_inner, real_inner_smul_left]

private theorem frame_symm (X : Points 4) (u : Vec 4) (a b : E) :
    ⟪weightedFrame X u a,b⟫ = ⟪a,weightedFrame X u b⟫ := by
  rw [real_inner_comm (weightedFrame X u b) a, frame_inner, frame_inner]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 2000000 in
theorem verifiedM143 (hM142 : M142) : M143 := by
  intro X Y q u v hsep hu hv p hp z
  dsimp only
  obtain ⟨p', hp', hnonneg, hcols, hrows, hrepr⟩ := hM142 X Y q u v hsep hu hv
  let x := weightedFrame X u z
  change q^2 * ⟪x,z⟫ - ⟪weightedFrame Y v x,x⟫ = ∑ j, ∑ i, v j * blockCoeff X Y q u i j * ⟪p i - Y j,x⟫^2
  have hpi (i : Fin 4) : ⟪p i,x⟫ = -q * ⟪X i,z⟫ := by
    change ⟪p i,weightedFrame X u z⟫ = _
    rw [← frame_symm, hp i, real_inner_smul_left]
  have hpi' (i : Fin 4) : ⟪p' i,x⟫ = ⟪p i,x⟫ := by
    change ⟪p' i, weightedFrame X u z⟫ = _
    rw [← frame_symm, hp' i, real_inner_smul_left, hpi]
  have hrepr' (j : Fin 4) : (∑ i, blockCoeff X Y q u i j * ⟪p i,x⟫) = ⟪Y j,x⟫ := by
    rw [← hrepr j, sum_inner]
    simp only [real_inner_smul_left, hpi']
  have hx : ⟪x,z⟫ = ∑ i, u i * ⟪X i,z⟫^2 := by
    dsimp [x]
    rw [frame_inner]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcol (j : Fin 4) :
      (∑ i, blockCoeff X Y q u i j * ⟪p i - Y j,x⟫^2) =
      (∑ i, blockCoeff X Y q u i j * ⟪p i,x⟫^2) - ⟪Y j,x⟫^2 := by
    have hid (i : Fin 4) : blockCoeff X Y q u i j * ⟪p i - Y j,x⟫^2 =
      blockCoeff X Y q u i j * ⟪p i,x⟫^2 -
      2*⟪Y j,x⟫*(blockCoeff X Y q u i j * ⟪p i,x⟫) +
      ⟪Y j,x⟫^2 * blockCoeff X Y q u i j := by rw [inner_sub_left]; ring
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrepr' j, hcols j]
    ring
  have hrhs : (∑ j, ∑ i, v j * blockCoeff X Y q u i j * ⟪p i - Y j,x⟫^2) =
      (∑ i, u i * ⟪p i,x⟫^2) - (∑ j, v j * ⟪Y j,x⟫^2) := by
    calc
      _ = ∑ j, v j * (∑ i, blockCoeff X Y q u i j * ⟪p i - Y j,x⟫^2) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ j, v j * ((∑ i, blockCoeff X Y q u i j * ⟪p i,x⟫^2) - ⟪Y j,x⟫^2) := by simp_rw [hcol]
      _ = (∑ j, ∑ i, blockCoeff X Y q u i j * v j * ⟪p i,x⟫^2) - (∑ j, v j * ⟪Y j,x⟫^2) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, hrows i]
  rw [hx, frame_inner, hrhs]
  simp_rw [hpi]
  simp only [Finset.mul_sum]
  ring
end Sphere.Proofs
