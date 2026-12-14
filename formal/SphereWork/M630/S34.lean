import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S34 : Box3 := ⟨⟨(-13682228376123), (-13613256959377)⟩, ⟨3698568643809, 3767540060555⟩, ⟨3767540060555, 3836511477301⟩⟩

private def tree_S34 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S34_ok : checkLTree box_S34 tree_S34 = true := by decide +kernel

lemma sound_S34 {a d g : Fin 3 → ℝ} (ha : InBox box_S34 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S34 check_S34_ok ha hf

end Sphere.Work.M630
