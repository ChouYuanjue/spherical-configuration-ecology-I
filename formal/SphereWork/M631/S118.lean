import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S118 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6892711423059, 7542494506904, 7542494506904, 6735545115140, 6892711423059, 6892711423059, 14173904187538, 7542494506904, 6735545115140, 6735545115140])

private theorem ok_S118 : checkTangTree 1 (12945464709885) (13124850997138) (13663009858897) (13842396146150) tree_S118 = true := by
  decide +kernel

theorem sound_S118 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13124850997138) (13663009858897) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S118 ok_S118 hin hvc

end Sphere.Work.M631
