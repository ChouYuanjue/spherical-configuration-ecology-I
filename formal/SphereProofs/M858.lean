import SphereTasks.Part8C
import SphereWork.M858.M3Main

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM858 (hM852 : M852) (hM854 : M854) (hM855 : M855) (hM856 : M856) : M858 := by
  intro X hsmall hp hrep
  exact Sphere.Proofs.M858Work.verifiedM858_m3 hM852 hM854 hM855 hM856 X hsmall hp hrep

end Sphere.Proofs
