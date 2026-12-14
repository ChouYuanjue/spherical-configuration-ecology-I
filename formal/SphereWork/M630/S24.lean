import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S24 : Box3 := ⟨⟨(-13751199792868), (-13199428458902)⟩, ⟨3629597227063, 3905482894047⟩, ⟨3353711560080, 3629597227063⟩⟩

private def tree_S24 : LTree :=
  (LTree.node 0 (-13475314125885) (LTree.node 1 3767540060555 (LTree.leaf 1 0 0) (LTree.leaf 1 0 0)) (LTree.leaf 1 0 0))

lemma check_S24_ok : checkLTree box_S24 tree_S24 = true := by decide +kernel

lemma sound_S24 {a d g : Fin 3 → ℝ} (ha : InBox box_S24 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S24 check_S24_ok ha hf

end Sphere.Work.M630
