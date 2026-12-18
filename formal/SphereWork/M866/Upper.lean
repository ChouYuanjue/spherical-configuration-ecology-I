import SphereWork.M866.Equations
import SphereWork.M866.Level

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open MeasureTheory
open scoped ENNReal

/-- Use a separate level set for each actual grouping. Extra equalities
at limit points do not need to persist across different strata. -/
theorem upper (h855 : M855) (h865 : M865) (r : ℕ) (hr : r ≤ 8) (b : Bool) :
    dimH (jointSet r b) ≤ (r : ℝ≥0∞) := by
  classical
  let S (R : Rel) := {p | p ∈ jointSet r b ∧ grouping p = R}
  have h (R : Rel) : dimH (S R) ≤ (r : ℝ≥0∞) := by
    apply level_bound (equations_smooth R)
    · rintro p ⟨hp,rfl⟩
      exact equations_zero hp.1
    · rintro p ⟨hp,rfl⟩
      have hs : smallSeven (chartSeven p) := hp.2.1
      have hR := full h855 hs
      have hd : groupDifference (chartSeven p) = 11-r := hp.2.2.2.2.1
      have hsum := (h865 _ hs.1 hR).2.2
      apply (kernel_le hp.1 hR).trans
      omega
  have hsub : jointSet r b ⊆ ⋃ R, S R :=
    fun p hp => mem_iUnion.mpr ⟨grouping p,hp,rfl⟩
  apply (dimH_mono hsub).trans
  rw [dimH_iUnion]
  exact iSup_le h

end Sphere.Proofs.M866Work
