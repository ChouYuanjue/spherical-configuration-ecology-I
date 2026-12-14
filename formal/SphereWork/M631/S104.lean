import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S104 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6925582647559, 7542494506904, 7542494506904, 6779293494737, 6925582647559, 6925582647559, 13940976849542, 7542494506904, 6779293494737, 6779293494737])

private theorem ok_S104 : checkTangTree 1 (12900618138071) (12945464709885) (13573316715270) (13663009858897) tree_S104 = true := by
  decide +kernel

theorem sound_S104 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12900618138071) (12945464709885) (13573316715270) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S104 ok_S104 hin hvc

end Sphere.Work.M631
