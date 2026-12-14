import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S29 : Box3 := ⟨⟨(-13751199792868), (-13682228376123)⟩, ⟨3664082935436, 3698568643809⟩, ⟨3836511477301, 3905482894047⟩⟩

private def tree_S29 : LTree :=
  (LTree.node 2 3870997185674 (LTree.node 0 (-13716714084496) (LTree.node 1 3681325789622 (LTree.node 2 3853754331487 (LTree.node 0 (-13733956938682) (LTree.node 0 (-13742578365775) (LTree.node 1 3672704362529 (LTree.node 2 3845132904394 (LTree.leaf 3 0 0) (LTree.node 0 (-13746889079322) (LTree.node 1 3668393648982 (LTree.node 2 3849443617940 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.node 2 3845132904394 (LTree.node 0 (-13746889079322) (LTree.node 1 3677015076075 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 3 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0))

lemma check_S29_ok : checkLTree box_S29 tree_S29 = true := by decide +kernel

lemma sound_S29 {a d g : Fin 3 → ℝ} (ha : InBox box_S29 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S29 check_S29_ok ha hf

end Sphere.Work.M630
