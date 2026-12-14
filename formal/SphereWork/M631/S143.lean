import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S143 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6857551178104, 7542494506904, 7542494506904, 6819845017167, 6857551178104, 6857551178104, 14000647195637, 7542494506904, 6819845017167, 6819845017167])

private theorem ok_S143 : checkTangTree 1 (13214544140764) (13304237284391) (13304237284391) (13483623571644) tree_S143 = true := by
  decide +kernel

theorem sound_S143 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13214544140764) (13304237284391) (13304237284391) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S143 ok_S143 hin hvc

end Sphere.Work.M631
