import SphereTasks.Part1A
import SphereTasks.Part2
import SphereTasks.Part3
import SphereTasks.Part5
import SphereTasks.Part8AB
import SphereWork.M815.GlueFinal

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM815 (hM320 : M320) (hM811 : M811) (hM814 : M814) (hM513 : M513)
    (hM514 : M514) (hM110 : M110) (hM201 : M201) (hM202 : M202) : M815 :=
  Sphere.Work.M815.glue_verifiedM815 hM320 hM811 hM814 hM513 hM514 hM110 hM201 hM202

end Sphere.Proofs
