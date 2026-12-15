import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S062 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6892711423059, 7542494506904, 7542494506904, 6819845017167, 6892711423059, 6892711423059, 13929584380138, 7542494506904, 6819845017167, 6819845017167])

private theorem ok_S062 : checkTangTree 1 (13080004425324) (13124850997138) (13393930428017) (13483623571644) tree_S062 = true := by
  decide +kernel

theorem sound_S062 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13080004425324) (13124850997138) (13393930428017) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S062 ok_S062 hin hvc

end Sphere.Work.M631
