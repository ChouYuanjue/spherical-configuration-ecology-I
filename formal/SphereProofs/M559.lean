import SphereWork.M559.Core

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M559

theorem verifiedM559 (hM125 : M125) (hM558 : M558) : M559 :=
  verified_M559_core hM125 hM558

end Sphere.Proofs
