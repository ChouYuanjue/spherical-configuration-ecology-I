import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S28 : Box3 := ⟨⟨(-13751199792868), (-13682228376123)⟩, ⟨3629597227063, 3664082935436⟩, ⟨3870997185674, 3905482894047⟩⟩

private def tree_S28 : LTree :=
  (LTree.node 0 (-13716714084496) (LTree.node 1 3646840081249 (LTree.node 2 3888240039860 (LTree.node 0 (-13733956938682) (LTree.node 0 (-13742578365775) (LTree.node 1 3638218654156 (LTree.node 2 3879618612767 (LTree.leaf 3 0 0) (LTree.node 0 (-13746889079322) (LTree.node 1 3633907940609 (LTree.node 2 3883929326313 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.node 2 3879618612767 (LTree.node 0 (-13746889079322) (LTree.node 1 3642529367702 (LTree.node 2 3875307899220 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 3 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0))

lemma check_S28_ok : checkLTree box_S28 tree_S28 = true := by decide +kernel

lemma sound_S28 {a d g : Fin 3 → ℝ} (ha : InBox box_S28 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S28 check_S28_ok ha hf

end Sphere.Work.M630
