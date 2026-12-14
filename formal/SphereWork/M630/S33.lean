import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S33 : Box3 := ⟨⟨(-13751199792868), (-13682228376123)⟩, ⟨3733054352182, 3767540060555⟩, ⟨3767540060555, 3836511477301⟩⟩

private def tree_S33 : LTree :=
  (LTree.node 2 3802025768928 (LTree.node 0 (-13716714084496) (LTree.node 1 3750297206368 (LTree.node 2 3784782914741 (LTree.node 0 (-13733956938682) (LTree.node 0 (-13742578365775) (LTree.node 1 3741675779275 (LTree.node 2 3776161487648 (LTree.leaf 3 0 0) (LTree.node 0 (-13746889079322) (LTree.node 1 3737365065728 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.node 2 3776161487648 (LTree.node 0 (-13746889079322) (LTree.node 1 3745986492821 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 3 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0))

lemma check_S33_ok : checkLTree box_S33 tree_S33 = true := by decide +kernel

lemma sound_S33 {a d g : Fin 3 → ℝ} (ha : InBox box_S33 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S33 check_S33_ok ha hf

end Sphere.Work.M630
