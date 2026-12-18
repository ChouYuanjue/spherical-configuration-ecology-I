import SphereTasks.Part6
import SphereWork.M622.Conclusion

namespace Sphere.Proofs
open Sphere.Tasks

/-- Uniform tenth-order phase and ring splitting at the critical tuning.
The change of variables uses h = 1 / √L and λ = c h⁶. In these coordinates
the divided energy and its stable minimizer have a regular germ at the origin. -/
theorem verifiedM622 (hM610 : M610) (hM612 : M612) (hM614 : M614) (hM615 : M615) (hM621 : M621) : M622 := by
  exact M622.phase_limit hM610 hM612 hM614 hM615 hM621

end Sphere.Proofs
