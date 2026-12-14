import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S14 : Box3 := ⟨⟨(-13751199792868), (-13613256959377)⟩, ⟨3560625810317, 3629597227063⟩, ⟨3767540060555, 3836511477301⟩⟩

private def tree_S14 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S14_ok : checkLTree box_S14 tree_S14 = true := by decide +kernel

lemma sound_S14 {a d g : Fin 3 → ℝ} (ha : InBox box_S14 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S14 check_S14_ok ha hf

end Sphere.Work.M630
