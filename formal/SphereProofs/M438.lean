import SphereWork.M438.K04
import SphereWork.M438.K05
import SphereWork.M438.K06
import SphereWork.M438.K07
import SphereWork.M438.K08
import SphereWork.M438.K09
import SphereWork.M438.K10
import SphereWork.M438.K11
import SphereWork.M438.K12
import SphereWork.M438.K13
import SphereWork.M438.K14
import SphereWork.M438.K15
import SphereWork.M438.K16
import SphereWork.M438.K17
import SphereWork.M438.K18
import SphereWork.M438.K19
import SphereWork.M438.K20
import SphereWork.M438.K21
import SphereWork.M438.K22
import SphereWork.M438.K23

namespace Sphere.Proofs

open Sphere.Tasks

theorem verifiedM438 (hM407 : M407) : M438 := by
  intro k hk1 hk2
  interval_cases k
  · exact Sphere.Work.M438.K04.prove hM407
  · exact Sphere.Work.M438.K05.prove hM407
  · exact Sphere.Work.M438.K06.prove hM407
  · exact Sphere.Work.M438.K07.prove hM407
  · exact Sphere.Work.M438.K08.prove hM407
  · exact Sphere.Work.M438.K09.prove hM407
  · exact Sphere.Work.M438.K10.prove hM407
  · exact Sphere.Work.M438.K11.prove hM407
  · exact Sphere.Work.M438.K12.prove hM407
  · exact Sphere.Work.M438.K13.prove hM407
  · exact Sphere.Work.M438.K14.prove hM407
  · exact Sphere.Work.M438.K15.prove hM407
  · exact Sphere.Work.M438.K16.prove hM407
  · exact Sphere.Work.M438.K17.prove hM407
  · exact Sphere.Work.M438.K18.prove hM407
  · exact Sphere.Work.M438.K19.prove hM407
  · exact Sphere.Work.M438.K20.prove hM407
  · exact Sphere.Work.M438.K21.prove hM407
  · exact Sphere.Work.M438.K22.prove hM407
  · exact Sphere.Work.M438.K23.prove hM407

end Sphere.Proofs
