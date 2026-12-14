import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S26 : Box3 := ⟨⟨(-13751199792868), (-13613256959377)⟩, ⟨3629597227063, 3698568643809⟩, ⟨3767540060555, 3836511477301⟩⟩

private def tree_S26 : LTree :=
  (LTree.node 0 (-13682228376123) (LTree.node 1 3664082935436 (LTree.leaf 1 0 0) (LTree.node 2 3802025768928 (LTree.leaf 1 0 0) (LTree.node 0 (-13716714084496) (LTree.node 1 3681325789622 (LTree.leaf 3 0 0) (LTree.node 2 3819268623114 (LTree.leaf 3 0 0) (LTree.node 0 (-13733956938682) (LTree.node 1 3689947216715 (LTree.node 2 3827890050207 (LTree.leaf 3 0 0) (LTree.node 0 (-13742578365775) (LTree.node 2 3832200763754 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0))) (LTree.node 2 3827890050207 (LTree.node 0 (-13742578365775) (LTree.node 1 3694257930262 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 1 0 0)))) (LTree.leaf 1 0 0)))) (LTree.leaf 1 0 0))

lemma check_S26_ok : checkLTree box_S26 tree_S26 = true := by decide +kernel

lemma sound_S26 {a d g : Fin 3 → ℝ} (ha : InBox box_S26 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S26 check_S26_ok ha hf

end Sphere.Work.M630
