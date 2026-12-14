import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S180 : TangTree :=
  (.cap1 1 4)

private theorem ok_S180 : checkTangTree 1 (12407305848127) (13842396146150) (15277486444172) (16712576742195) tree_S180 = true := by
  decide +kernel

theorem sound_S180 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13842396146150) (15277486444172) (16712576742195) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S180 ok_S180 hin hvc

end Sphere.Work.M631
