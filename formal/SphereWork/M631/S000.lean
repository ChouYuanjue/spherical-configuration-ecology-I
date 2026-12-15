import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S000 : TangTree :=
  (.split 0 (13842396146150) (.capcyc [4, 3, 2, 1, 0, 4] ![7542494506904, 7542494506904, 6735545115140, 4367350904009, 7542494506904, 6735545115140, 4367350904009, 6735545115140, 4367350904009, 10346346446085]) (.cap1 3 4))

private theorem ok_S000 : checkTangTree 0 (10972215550105) (16712576742195) (10972215550105) (16712576742195) tree_S000 = true := by
  decide +kernel

theorem sound_S000 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (16712576742195) (10972215550105) (16712576742195) b0 b1) (hvc : ValidMirrorConfig 0 b0 b1 φ) :
    sevenBudget < orbitEnergy 0 b0 b1 φ :=
  checkTangTree_sound tree_S000 ok_S000 hin hvc

end Sphere.Work.M631
