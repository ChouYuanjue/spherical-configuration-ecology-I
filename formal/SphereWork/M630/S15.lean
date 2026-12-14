import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S15 : Box3 := ⟨⟨(-13751199792868), (-13682228376123)⟩, ⟨3560625810317, 3595111518690⟩, ⟨3836511477301, 3905482894047⟩⟩

private def tree_S15 : LTree :=
  (LTree.leaf 3 0 0)

lemma check_S15_ok : checkLTree box_S15 tree_S15 = true := by decide +kernel

lemma sound_S15 {a d g : Fin 3 → ℝ} (ha : InBox box_S15 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S15 check_S15_ok ha hf

end Sphere.Work.M630
