import SphereTasks.Part6
import SphereTasks.Part8C
import SphereWork.M863.FixedKernelContradiction

/-! Compression rank of the persistent seven-point Gram grouping.  The first
part is rank–nullity.  In dimension at most two, the two possible zero
velocity blocks are each contradictory, by an extreme matching and by a
one-sided fixed-kernel line, respectively. -/
noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks M863Work
open scoped RealInnerProductSpace

theorem verifiedM863 (hM634 : M634) (hM855 : M855) (hM857 : M857)
    (hM862 : M862) (hM633 : M633) (hM854 : M854) : M863 := by
  intro X hsmall hp
  have hX := fullRank_of_small hM855 X hsmall
  have hformula := compression_dimension_formula X hX
  change _ ∧ 3 ≤ blockRank7 X
  refine ⟨hformula,?_⟩
  by_contra! hr
  have hm := mass_nonzero_on_kernel X hsmall hX
  have hdim := zeroSum_finrank_three X hX hm
  obtain ⟨w,hw,hwm,hwo⟩ := orthogonal_mass_vector X hm
  have hz : ∃ z∈kernelZeroSum X,z ≠ 0 := by
    by_contra! h
    have he : kernelZeroSum X=⊥ := (Submodule.eq_bot_iff _).mpr (fun z hz => h z hz)
    rw [he,finrank_bot] at hdim
    contradiction
  obtain ⟨z,hz,hz0⟩ := hz
  have hr' : Module.finrank ℝ (compressedRange X)≤2 := by
    change Module.finrank ℝ (groupedCompression X).range ≤ 2
    rw [groupedCompression_range,hformula]
    omega
  have hs := compressedRange_eq_two X hsmall.1 hz hz0 hw hwm hr'
  have hnot_first :
      ¬(∀ v, allowedVelocity X v → ∀ z∈kernelZeroSum X,vertexMap v z=0) := by
    intro hfirst
    exact matching_no_scalar hM634 hM855 hM633 hsmall hdim
      (fun a ha => scalar_group_action X hsmall.1 hX hs hfirst a ha)
  have hsecond :=
    (velocity_global_dichotomy hM862 hsmall hp hs hdim hw hwo).resolve_left hnot_first
  have hactive : ∃ v, allowedVelocity X v ∧ ∃ z∈kernelZeroSum X,vertexMap v z≠0 := by
    push_neg at hnot_first
    exact hnot_first
  exact mass_branch_impossible hM854 hM857 hM862 hsmall hX hp hs hdim hw hwm hsecond hactive

end Sphere.Proofs
