import SphereTasks.Part6
import SphereWork.M624.Global

namespace Sphere.Proofs
open Sphere.Tasks

/-- A cubic minorant of each exponential permits a global comparison.
The fourth-order identity is proved for arbitrary critical displacements
and stable corrections in `SphereWork.M624.Quartic`, so the one-parameter
expansion supplied by M613 is not needed separately. -/
theorem verifiedM624 (hM606 : M606) (hM610 : M610) (hM613 : M613) (hM621 : M621) : M624 := by
  have _ := hM613
  exact M624.uniform_unique hM606.2 hM610 hM621

end Sphere.Proofs
