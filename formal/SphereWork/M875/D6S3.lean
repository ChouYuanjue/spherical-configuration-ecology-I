import SphereWork.M875.Core
import SphereWork.M875.D6Data
import SphereWork.M875.D6Accs

namespace Sphere.Work.M875

lemma cert6_d6s3_ok : sumStepF d6a3 (certChunk3 cert6) d6a4 = true := by decide +kernel

end Sphere.Work.M875
