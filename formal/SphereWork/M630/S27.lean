import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S27 : Box3 := ⟨⟨(-13751199792868), (-13682228376123)⟩, ⟨3629597227063, 3664082935436⟩, ⟨3836511477301, 3870997185674⟩⟩

private def tree_S27 : LTree :=
  (LTree.node 0 (-13716714084496) (LTree.node 1 3646840081249 (LTree.leaf 3 0 0) (LTree.node 2 3853754331487 (LTree.leaf 3 0 0) (LTree.node 0 (-13733956938682) (LTree.node 1 3655461508342 (LTree.node 2 3862375758580 (LTree.leaf 3 0 0) (LTree.node 0 (-13742578365775) (LTree.node 2 3866686472127 (LTree.node 0 (-13746889079322) (LTree.node 1 3651150794795 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0))) (LTree.node 2 3862375758580 (LTree.node 0 (-13742578365775) (LTree.node 1 3659772221889 (LTree.node 0 (-13746889079322) (LTree.node 2 3858065045033 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 1 0 0)))) (LTree.leaf 1 0 0))

lemma check_S27_ok : checkLTree box_S27 tree_S27 = true := by decide +kernel

lemma sound_S27 {a d g : Fin 3 → ℝ} (ha : InBox box_S27 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S27 check_S27_ok ha hf

end Sphere.Work.M630
