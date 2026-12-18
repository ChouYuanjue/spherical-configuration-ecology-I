import SphereTasks.Part1A
import SphereTasks.Part5C
import SphereWork.M595.Adapter

namespace Sphere.Proofs
open Sphere.Tasks

/-- The external source binding is installed and reviewed separately by Dot. -/
theorem verifiedM595 (hM594 : M594) (hM101 : M101) : M595 :=
  Sphere.Work.M595.installedM595 hM594 hM101

end Sphere.Proofs
