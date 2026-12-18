import SphereTasks.Part2
import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part5
import SphereWork.M564.Global

namespace Sphere.Proofs
open Sphere.Tasks M564Work

theorem verifiedM564 (hM332 : M332) (hM422 : M422) (hM204 : M204) (hM501 : M501) (hM514 : M514) (hM561 : M561) (hM562 : M562) (hM563 : M563) (hM201 : M201) : M564 := by
  obtain ⟨C⟩ := exist_coords hM332 hM422 hM562
  obtain ⟨r,s,hr,hs,local_min⟩ := local_minima C hM332 hM422 hM201 hM561 hM514
  exact global_minima hM201 hM204 hM501 hM563 hr hs local_min

end Sphere.Proofs
