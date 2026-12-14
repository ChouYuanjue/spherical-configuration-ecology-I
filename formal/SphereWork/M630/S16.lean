import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S16 : Box3 := ⟨⟨(-13751199792868), (-13682228376123)⟩, ⟨3595111518690, 3629597227063⟩, ⟨3836511477301, 3870997185674⟩⟩

private def tree_S16 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S16_ok : checkLTree box_S16 tree_S16 = true := by decide +kernel

lemma sound_S16 {a d g : Fin 3 → ℝ} (ha : InBox box_S16 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S16 check_S16_ok ha hf

end Sphere.Work.M630
