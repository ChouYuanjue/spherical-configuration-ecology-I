import SphereWork.M875.Core
import SphereWork.M875.D6Data

namespace Sphere.Work.M875

lemma cert6_meta_ok : metaCheckF cert6 = true := by decide +kernel
lemma cert6_w_ok : wDataCheckF 6 cert6.wData = true := by decide +kernel

end Sphere.Work.M875
