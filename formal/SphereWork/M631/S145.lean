import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S145 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6819845017167, 7542494506904, 7542494506904, 6735545115140, 6819845017167, 6819845017167, 14159572711085, 7542494506904, 6735545115140, 6735545115140])

private theorem ok_S145 : checkTangTree 1 (13124850997138) (13483623571644) (13483623571644) (13842396146150) tree_S145 = true := by
  decide +kernel

theorem sound_S145 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13483623571644) (13483623571644) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S145 ok_S145 hin hvc

end Sphere.Work.M631
