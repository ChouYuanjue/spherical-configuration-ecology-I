import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S178 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6892711423059, 7542494506904, 7542494506904, 6196453620069, 6892711423059, 6892711423059, 15185374651104, 7542494506904, 6196453620069, 6196453620069])

private theorem ok_S178 : checkTangTree 1 (12407305848127) (13124850997138) (14559941295161) (15277486444172) tree_S178 = true := by
  decide +kernel

theorem sound_S178 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13124850997138) (14559941295161) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S178 ok_S178 hin hvc

end Sphere.Work.M631
