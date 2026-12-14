import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S18 : Box3 := ⟨⟨(-13751199792868), (-13716714084496)⟩, ⟨3612354372876, 3629597227063⟩, ⟨3870997185674, 3888240039860⟩⟩

private def tree_S18 : LTree :=
  (LTree.node 0 (-13733956938682) (LTree.node 1 3620975799969 (LTree.leaf 1 0 0) (LTree.node 0 (-13742578365775) (LTree.node 2 3879618612767 (LTree.leaf 1 0 0) (LTree.node 1 3625286513516 (LTree.leaf 3 0 0) (LTree.leaf 3 0 0))) (LTree.leaf 1 0 0))) (LTree.leaf 1 0 0))

lemma check_S18_ok : checkLTree box_S18 tree_S18 = true := by decide +kernel

lemma sound_S18 {a d g : Fin 3 → ℝ} (ha : InBox box_S18 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S18 check_S18_ok ha hf

end Sphere.Work.M630
