import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S117 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6892711423059, 7542494506904, 7542494506904, 6779293494737, 6892711423059, 6892711423059, 14007119336699, 7542494506904, 6779293494737, 6779293494737])

private theorem ok_S117 : checkTangTree 1 (13035157853511) (13124850997138) (13483623571644) (13663009858897) tree_S117 = true := by
  decide +kernel

theorem sound_S117 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13124850997138) (13483623571644) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S117 ok_S117 hin hvc

end Sphere.Work.M631
