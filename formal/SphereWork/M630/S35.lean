import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S35 : Box3 := ⟨⟨(-13751199792868), (-13613256959377)⟩, ⟨3698568643809, 3767540060555⟩, ⟨3836511477301, 3905482894047⟩⟩

private def tree_S35 : LTree :=
  (LTree.leaf 2 0 0)

lemma check_S35_ok : checkLTree box_S35 tree_S35 = true := by decide +kernel

lemma sound_S35 {a d g : Fin 3 → ℝ} (ha : InBox box_S35 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S35 check_S35_ok ha hf

end Sphere.Work.M630
