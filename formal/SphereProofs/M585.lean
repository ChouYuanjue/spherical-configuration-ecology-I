import SphereTasks.Part1A
import SphereTasks.Part5

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM585 (hM108 : M108) (hM505 : M505) (hM584 : M584) : M585 := by
  unfold M584 at hM584
  obtain ⟨ε, hε⟩ := hM584.exists
  obtain ⟨H, hH⟩ := hε.exists
  obtain ⟨B, _, _, _, _, hspec, X, hmin, htype, hrank⟩ := hH.exists
  exact hM505 8 3 2 (centeredTriple ε H B) X D2d [4,4] (Or.inr rfl)
    hspec hmin htype hrank hM108.2.2.2.1

end Sphere.Proofs
