import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S43 : Box3 := ⟨⟨(-4922858449411), 3905482894047⟩, ⟨(-13751199792868), 3905482894047⟩, ⟨(-13751199792868), 3905482894047⟩⟩

private def tree_S43 : LTree :=
  (LTree.node 1 (-4922858449411) (LTree.node 2 (-4922858449411) (LTree.node 0 (-508687777682) (LTree.leaf 1 0 0) (LTree.leaf 1 0 0)) (LTree.node 0 (-508687777682) (LTree.leaf 1 0 0) (LTree.leaf 1 0 0))) (LTree.node 2 (-4922858449411) (LTree.node 0 (-508687777682) (LTree.leaf 1 0 0) (LTree.node 1 (-508687777682) (LTree.leaf 1 0 0) (LTree.leaf 1 0 0))) (LTree.leaf 1 0 0)))

lemma check_S43_ok : checkLTree box_S43 tree_S43 = true := by decide +kernel

lemma sound_S43 {a d g : Fin 3 → ℝ} (ha : InBox box_S43 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S43 check_S43_ok ha hf

end Sphere.Work.M630
