import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S061 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6901134611132, 7542494506904, 7542494506904, 6819845017167, 6901134611132, 6901134611132, 13931646588295, 7542494506904, 6819845017167, 6819845017167])

private theorem ok_S061 : checkTangTree 1 (13035157853511) (13080004425324) (13438776999830) (13483623571644) tree_S061 = true := by
  decide +kernel

theorem sound_S061 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13080004425324) (13438776999830) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S061 ok_S061 hin hvc

end Sphere.Work.M631
