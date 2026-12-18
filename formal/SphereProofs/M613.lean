import SphereTasks.Part6
import SphereWork.M613.Optimum

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM613 (hM610 : M610) (hM612 : M612) : M613 := by
  refine ⟨?_,?_⟩
  · intro p A
    exact M613Work.rayFourth p A
  · intro W P h
    exact M613Work.responseOptimum hM610 h

end Sphere.Proofs
