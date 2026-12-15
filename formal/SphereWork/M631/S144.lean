import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S144 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6819845017167, 7542494506904, 7542494506904, 6819845017167, 6819845017167, 6819845017167, 14154835917325, 7542494506904, 6819845017167, 6819845017167])

private theorem ok_S144 : checkTangTree 1 (13304237284391) (13483623571644) (13304237284391) (13483623571644) tree_S144 = true := by
  decide +kernel

theorem sound_S144 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13304237284391) (13483623571644) (13304237284391) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S144 ok_S144 hin hvc

end Sphere.Work.M631
