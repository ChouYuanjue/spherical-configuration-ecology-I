import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S176 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6956386659418, 7542494506904, 7542494506904, 6518930549669, 6956386659418, 6956386659418, 14279627883091, 7542494506904, 6518930549669, 6518930549669])

private theorem ok_S176 : checkTangTree 1 (12407305848127) (12766078422632) (14201168720655) (14559941295161) tree_S176 = true := by
  decide +kernel

theorem sound_S176 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (12766078422632) (14201168720655) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S176 ok_S176 hin hvc

end Sphere.Work.M631
