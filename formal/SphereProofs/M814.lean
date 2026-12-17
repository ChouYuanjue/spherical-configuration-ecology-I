import SphereTasks.Part1B
import SphereTasks.Part4
import SphereTasks.Part8AB
import SphereWork.M814.Curvature

namespace Sphere.Proofs
open Sphere.Tasks
open Sphere.Work.M814

theorem verifiedM814 (hM811 : M811) (hM812 : M812) (hM813 : M813) (hM403 : M403) (hM121 : M121) (hM122 : M122) : M814 := by
  refine ⟨fun _ hv u => truncation_compare hM812 hM813 hv u, ?_, ?_⟩
  · intro f hf c v _ hd hv hpos
    exact ⟨lt_of_lt_of_le (mul_pos cubicRate_pos (sq_pos_of_pos hpos)) (cubic_gap_bound hM811 hv),
      arc_energy_bound hM811 hM812 hM813 hM403 hM122 f hf c v hd hv⟩
  · exact arc_curvature hM811 hM812 hM813 hM403 hM122

end Sphere.Proofs
