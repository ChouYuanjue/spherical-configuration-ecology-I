import SphereWork.M631.TreeCore

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private def tree_S103 : TangTree :=
  (.capcyc [4, 3, 2, 1, 4] ![6933469468327, 7542494506904, 7542494506904, 6779293494737, 6933469468327, 6933469468327, 13945150276361, 7542494506904, 6779293494737, 6779293494737])

private theorem ok_S103 : checkTangTree 1 (12855771566258) (12900618138071) (13618163287083) (13663009858897) tree_S103 = true := by
  decide +kernel

theorem sound_S103 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12855771566258) (12900618138071) (13618163287083) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ :=
  checkTangTree_sound tree_S103 ok_S103 hin hvc

end Sphere.Work.M631
