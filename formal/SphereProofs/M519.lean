import SphereTasks.Part1A
import SphereTasks.Part5B

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM519 (hM101 : M101) (hM589 : M589) (hM590 : M590) (hM591 : M591) :
    M519 := by
  obtain ⟨hconfig, hvalue, ⟨σ, hσ⟩, hstep⟩ := hM589
  refine ⟨hconfig, hvalue, ?_, ?_⟩
  · exact (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℝ E, σ, hσ⟩
  · intro X hX
    apply codeComparison hX hvalue (hM590 X hX) (hM101 8 X optEight).1
    intro heq
    obtain ⟨τ, hτ⟩ := hM591 X hX heq
    exact ⟨τ, fun i j => (hτ i j).trans (hstep (τ i) (τ j)).symm⟩

end Sphere.Proofs
