import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S179 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6735545115140, 7542494506904, 7542494506904, 6196453620069, 6735545115140, 6735545115140, 14920050537257, 7542494506904, 6196453620069, 6196453620069])

private theorem ok_S179 : checkTangTree 1 (13124850997138) (13842396146150) (13842396146150) (15277486444172) tree_S179 = true := by
  decide +kernel

theorem sound_S179 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13842396146150) (13842396146150) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S179 ok_S179 hin hvc

end Sphere.Work.M631
