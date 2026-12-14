import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S181 : TangTree :=
  (.cap1 1 4)

private theorem ok_S181 : checkTangTree 1 (13842396146150) (16712576742195) (13842396146150) (16712576742195) tree_S181 = true := by
  decide +kernel

theorem sound_S181 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13842396146150) (16712576742195) (13842396146150) (16712576742195) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S181 ok_S181 hin hvc

end Sphere.Work.M631
