import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S146 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6735545115140, 7542494506904, 7542494506904, 6735545115140, 6735545115140, 6735545115140, 14890403175078, 7542494506904, 6735545115140, 6735545115140])

private theorem ok_S146 : checkTangTree 1 (13483623571644) (13842396146150) (13483623571644) (13842396146150) tree_S146 = true := by
  decide +kernel

theorem sound_S146 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13483623571644) (13842396146150) (13483623571644) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S146 ok_S146 hin hvc

end Sphere.Work.M631
