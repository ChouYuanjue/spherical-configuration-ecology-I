import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S140 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6884145341560, 7542494506904, 7542494506904, 6839033955277, 6884145341560, 6884145341560, 13928040375170, 7542494506904, 6839033955277, 6839033955277])

private theorem ok_S140 : checkTangTree 1 (13124850997138) (13169697568951) (13349083856204) (13393930428017) tree_S140 = true := by
  decide +kernel

theorem sound_S140 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13169697568951) (13349083856204) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S140 ok_S140 hin hvc

end Sphere.Work.M631
