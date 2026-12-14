import SphereWork.M875.Core
import SphereWork.M875.D6Data
import SphereWork.M875.D6Accs
import SphereWork.M875.D6W
import SphereWork.M875.D6S0
import SphereWork.M875.D6S1
import SphereWork.M875.D6S2
import SphereWork.M875.D6S3
import SphereWork.M875.D6S4

namespace Sphere.Work.M875

open Sphere.Tasks

theorem d6_not_cert (h871 : M871) (h872 : M872) (h873 : M873) : ¬ cCertificate 6 (16787 / 2500) :=
  verified_of_certF_split cert6 d6a1 d6a2 d6a3 d6a4
    (by decide) (by decide) (by decide) (by decide)
    cert6_meta_ok cert6_w_ok
    cert6_d6s0_ok cert6_d6s1_ok cert6_d6s2_ok cert6_d6s3_ok cert6_d6s4_ok
    h871 h872 h873 (by decide)

end Sphere.Work.M875
