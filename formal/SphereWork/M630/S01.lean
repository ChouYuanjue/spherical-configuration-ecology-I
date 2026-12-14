import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S01 : Box3 := ⟨⟨(-13751199792868), (-4922858449411)⟩, ⟨(-4922858449411), 3905482894047⟩, ⟨(-13751199792868), (-4922858449411)⟩⟩

private def tree_S01 : LTree :=
  (LTree.node 1 (-508687777682) (LTree.leaf 1 0 0) (LTree.leaf 1 0 0))

lemma check_S01_ok : checkLTree box_S01 tree_S01 = true := by decide +kernel

lemma sound_S01 {a d g : Fin 3 → ℝ} (ha : InBox box_S01 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S01 check_S01_ok ha hf

end Sphere.Work.M630
