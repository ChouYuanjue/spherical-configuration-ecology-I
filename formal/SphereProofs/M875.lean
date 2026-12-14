import SphereTasks.Part8C
import SphereWork.M875.Core
import SphereWork.M875.D5
import SphereWork.M875.D6

namespace Sphere.Proofs

open Sphere.Tasks

theorem verifiedM875 (h871 : M871) (h872 : M872) (h873 : M873) : M875 := by
  intro d hd5 hd6
  have hd : d = 5 ∨ d = 6 := by omega
  rcases hd with rfl | rfl
  · exact Sphere.Work.M875.d5_not_cert h871 h872 h873
  · exact Sphere.Work.M875.d6_not_cert h871 h872 h873

end Sphere.Proofs
