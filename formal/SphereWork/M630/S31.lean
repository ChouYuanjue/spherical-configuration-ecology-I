import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S31 : Box3 := ⟨⟨(-13751199792868), (-13682228376123)⟩, ⟨3698568643809, 3733054352182⟩, ⟨3767540060555, 3802025768928⟩⟩

private def tree_S31 : LTree :=
  (LTree.node 0 (-13716714084496) (LTree.node 1 3715811497995 (LTree.leaf 3 0 0) (LTree.node 2 3784782914741 (LTree.leaf 3 0 0) (LTree.node 0 (-13733956938682) (LTree.node 1 3724432925088 (LTree.node 2 3793404341834 (LTree.leaf 3 0 0) (LTree.node 0 (-13742578365775) (LTree.node 2 3797715055381 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0))) (LTree.node 2 3793404341834 (LTree.node 0 (-13742578365775) (LTree.node 1 3728743638635 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 1 0 0)))) (LTree.leaf 1 0 0))

lemma check_S31_ok : checkLTree box_S31 tree_S31 = true := by decide +kernel

lemma sound_S31 {a d g : Fin 3 → ℝ} (ha : InBox box_S31 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S31 check_S31_ok ha hf

end Sphere.Work.M630
