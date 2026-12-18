import SphereTasks.Part8C
import SphereWork.M866.Represent
import SphereWork.M866.Upper

namespace Sphere.Proofs
open Sphere.Tasks M866Work

theorem verifiedM866 (hM855 : M855) (hM857 : M857) (hM858 : M858) (hM860 : M860) (hM861 : M861) (hM863 : M863) (hM864 : M864) (hM865 : M865) : M866 := by
  constructor
  · exact represent hM855 hM857 hM858 hM860 hM861 hM863 hM864 hM865
  · intro r _ hr b
    exact upper hM855 hM865 r hr b

end Sphere.Proofs
