import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S19 : Box3 := ⟨⟨(-13751199792868), (-13716714084496)⟩, ⟨3612354372876, 3629597227063⟩, ⟨3888240039860, 3905482894047⟩⟩

private def tree_S19 : LTree :=
  (LTree.node 0 (-13733956938682) (LTree.node 1 3620975799969 (LTree.node 2 3896861466953 (LTree.node 0 (-13742578365775) (LTree.node 0 (-13746889079322) (LTree.node 1 3616665086422 (LTree.leaf 3 0 0) (LTree.node 2 3892550753406 (LTree.leaf 3 0 0) (LTree.node 1 3618820443195 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)))) (LTree.leaf 1 0 0)) (LTree.leaf 1 0 0)) (LTree.node 0 (-13742578365775) (LTree.node 2 3901172180500 (LTree.node 0 (-13746889079322) (LTree.node 1 3616665086422 (LTree.node 2 3899016823726 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0))) (LTree.node 2 3896861466953 (LTree.node 0 (-13742578365775) (LTree.node 1 3625286513516 (LTree.node 0 (-13746889079322) (LTree.node 2 3892550753406 (LTree.node 1 3623131156742 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 1 0 0))

lemma check_S19_ok : checkLTree box_S19 tree_S19 = true := by decide +kernel

lemma sound_S19 {a d g : Fin 3 → ℝ} (ha : InBox box_S19 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S19 check_S19_ok ha hf

end Sphere.Work.M630
