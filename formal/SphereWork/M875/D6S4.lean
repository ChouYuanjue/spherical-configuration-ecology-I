import SphereWork.M875.Core
import SphereWork.M875.D6Data
import SphereWork.M875.D6Accs

namespace Sphere.Work.M875

lemma cert6_d6s4_ok : sumStepF d6a4 (certChunk4 cert6) (constRowKF 6 (KValF.ofFQ cert6.diffRhs)) = true := by decide +kernel

end Sphere.Work.M875
