import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S32 : Box3 := ⟨⟨(-13751199792868), (-13682228376123)⟩, ⟨3698568643809, 3733054352182⟩, ⟨3802025768928, 3836511477301⟩⟩

private def tree_S32 : LTree :=
  (LTree.node 0 (-13716714084496) (LTree.node 1 3715811497995 (LTree.node 2 3819268623114 (LTree.node 0 (-13733956938682) (LTree.node 0 (-13742578365775) (LTree.node 1 3707190070902 (LTree.node 2 3810647196021 (LTree.leaf 3 0 0) (LTree.node 0 (-13746889079322) (LTree.node 1 3702879357355 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.node 2 3810647196021 (LTree.node 0 (-13746889079322) (LTree.node 1 3711500784448 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 3 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0))

lemma check_S32_ok : checkLTree box_S32 tree_S32 = true := by decide +kernel

lemma sound_S32 {a d g : Fin 3 → ℝ} (ha : InBox box_S32 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S32 check_S32_ok ha hf

end Sphere.Work.M630
