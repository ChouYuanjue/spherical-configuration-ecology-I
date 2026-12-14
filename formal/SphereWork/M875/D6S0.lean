import SphereWork.M875.Core
import SphereWork.M875.D6Data
import SphereWork.M875.D6Accs

namespace Sphere.Work.M875

lemma cert6_d6s0_ok : sumStepF (evalRowZeroF 6) (certChunk0 cert6) d6a1 = true := by decide +kernel

end Sphere.Work.M875
