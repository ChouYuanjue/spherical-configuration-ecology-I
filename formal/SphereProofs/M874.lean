import SphereTasks.Part8C
import SphereWork.M874.Core
import SphereWork.M874.D234

namespace Sphere.Proofs

open Sphere.Tasks

theorem verifiedM874 (h871 : M871) (h872 : M872) : M874 := by
  intro d hd2 hd4
  have hd : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hd with rfl | rfl | rfl
  · exact Sphere.Work.M874.d2_not_cert h871 h872
  · exact Sphere.Work.M874.d3_not_cert h871 h872
  · exact Sphere.Work.M874.d4_not_cert h871 h872

end Sphere.Proofs
