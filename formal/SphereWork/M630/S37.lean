import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S37 : Box3 := ⟨⟨(-13751199792868), (-13475314125885)⟩, ⟨3767540060555, 3905482894047⟩, ⟨3629597227063, 3905482894047⟩⟩

private def tree_S37 : LTree :=
  (LTree.node 2 3767540060555 (LTree.leaf 2 0 11285685259383) (LTree.node 0 (-13613256959377) (LTree.leaf 2 0 0) (LTree.leaf 1 0 0)))

lemma check_S37_ok : checkLTree box_S37 tree_S37 = true := by decide +kernel

lemma sound_S37 {a d g : Fin 3 → ℝ} (ha : InBox box_S37 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S37 check_S37_ok ha hf

end Sphere.Work.M630
