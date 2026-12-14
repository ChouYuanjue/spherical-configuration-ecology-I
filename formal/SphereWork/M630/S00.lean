import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S00 : Box3 := ⟨⟨(-13751199792868), (-4922858449411)⟩, ⟨(-13751199792868), (-4922858449411)⟩, ⟨(-13751199792868), 3905482894047⟩⟩

private def tree_S00 : LTree :=
  (LTree.node 2 (-4922858449411) (LTree.leaf 1 0 0) (LTree.node 2 (-508687777682) (LTree.leaf 1 0 0) (LTree.node 0 (-9337029121140) (LTree.node 1 (-9337029121140) (LTree.leaf 1 0 0) (LTree.leaf 1 0 0)) (LTree.leaf 1 0 0))))

lemma check_S00_ok : checkLTree box_S00 tree_S00 = true := by decide +kernel

lemma sound_S00 {a d g : Fin 3 → ℝ} (ha : InBox box_S00 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S00 check_S00_ok ha hf

end Sphere.Work.M630
