import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S30 : Box3 := ⟨⟨(-13682228376123), (-13613256959377)⟩, ⟨3629597227063, 3698568643809⟩, ⟨3836511477301, 3905482894047⟩⟩

private def tree_S30 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S30_ok : checkLTree box_S30 tree_S30 = true := by decide +kernel

lemma sound_S30 {a d g : Fin 3 → ℝ} (ha : InBox box_S30 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S30 check_S30_ok ha hf

end Sphere.Work.M630
