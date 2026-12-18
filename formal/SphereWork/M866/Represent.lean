import SphereWork.M866.Normalize
import SphereWork.M866.Persist

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- Apply the structural inputs after moving the entire analytic family.
This also transports any condition on the outer rank without fixing a
basis of symmetric matrices. -/
theorem represent (h855 : M855) (h857 : M857) (h858 : M858) (h860 : M860)
    (h861 : M861) (h863 : M863) (h864 : M864) (h865 : M865)
    (X : P) (h : smallSeven X) (hp : persistentAt X) (hr : (repeatedEdges X).Nonempty) :
    ∃ (b : Bool) (p : Params), p ∈ jointSet (tangentRank7 X) b ∧
      shape X = shape (chartSeven p) := by
  obtain ⟨Q,σ,b,p,he,hb,hstd⟩ := normalize h855 h hr
  let Y := move Q σ X
  have hc : smallSeven Y := move_small Q σ h
  have hy : persistentAt Y := move_persistent Q σ hp
  have hrep : (repeatedEdges Y).Nonempty := standard_repeat hstd
  have ht : tangentRank7 Y = tangentRank7 X := move_rank Q σ h857 h hp
  have hdiff : groupDifference Y = 11 - tangentRank7 X := by
    have a := (h865 Y hc.1 (full h855 hc)).2.2
    omega
  refine ⟨b,p,?_,?_⟩
  · rw [jointSet,Set.mem_ofPred_eq,he]
    exact ⟨hb,hc,hstd,(rank_eq h857 hc hy).trans ht,hdiff,
      h858 Y hc hy hrep,h860 Y hc hy hrep,h861 Y hc hy hrep,(h863 Y hc hy).2,
      fun h3 => ht ▸ h864 Y hc hy h3⟩
  · rw [he,eq_comm,shape_eq_iff]
    exact ⟨Q,σ,fun _ => rfl⟩

end Sphere.Proofs.M866Work
