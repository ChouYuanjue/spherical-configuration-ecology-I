import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S114 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6917566767666, 7542494506904, 7542494506904, 6799945546719, 6917566767666, 6917566767666, 13937338590412, 7542494506904, 6799945546719, 6799945546719])

private theorem ok_S114 : checkTangTree 1 (12945464709885) (12990311281698) (13528470143457) (13573316715270) tree_S114 = true := by
  decide +kernel

theorem sound_S114 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12990311281698) (13528470143457) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S114 ok_S114 hin hvc

end Sphere.Work.M631
