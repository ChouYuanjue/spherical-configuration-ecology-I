import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S116 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6909418553424, 7542494506904, 7542494506904, 6779293494737, 6909418553424, 6909418553424, 14013630651655, 7542494506904, 6779293494737, 6779293494737])

private theorem ok_S116 : checkTangTree 1 (12945464709885) (13035157853511) (13573316715270) (13663009858897) tree_S116 = true := by
  decide +kernel

theorem sound_S116 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13035157853511) (13573316715270) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S116 ok_S116 hin hvc

end Sphere.Work.M631
