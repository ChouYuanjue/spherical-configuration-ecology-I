import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S115 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6909418553424, 7542494506904, 7542494506904, 6799945546719, 6909418553424, 6909418553424, 13934230047534, 7542494506904, 6799945546719, 6799945546719])

private theorem ok_S115 : checkTangTree 1 (12990311281698) (13035157853511) (13483623571644) (13573316715270) tree_S115 = true := by
  decide +kernel

theorem sound_S115 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12990311281698) (13035157853511) (13483623571644) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S115 ok_S115 hin hvc

end Sphere.Work.M631
