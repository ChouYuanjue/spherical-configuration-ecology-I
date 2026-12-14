import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S142 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6875432582858, 7542494506904, 7542494506904, 6819845017167, 6875432582858, 6875432582858, 14002800247025, 7542494506904, 6819845017167, 6819845017167])

private theorem ok_S142 : checkTangTree 1 (13124850997138) (13214544140764) (13393930428017) (13483623571644) tree_S142 = true := by
  decide +kernel

theorem sound_S142 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13214544140764) (13393930428017) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S142 ok_S142 hin hvc

end Sphere.Work.M631
