import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S17 : Box3 := ⟨⟨(-13751199792868), (-13716714084496)⟩, ⟨3595111518690, 3612354372876⟩, ⟨3870997185674, 3905482894047⟩⟩

private def tree_S17 : LTree :=
  (LTree.node 2 3888240039860 (LTree.leaf 1 0 0) (LTree.node 0 (-13733956938682) (LTree.node 2 3896861466953 (LTree.leaf 1 0 0) (LTree.node 0 (-13742578365775) (LTree.node 1 3603732945783 (LTree.leaf 1 0 0) (LTree.node 2 3901172180500 (LTree.leaf 3 0 0) (LTree.node 0 (-13746889079322) (LTree.node 1 3608043659329 (LTree.leaf 3 0 0) (LTree.node 1 3610199016102 (LTree.node 2 3903327537273 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 2 0 0))) (LTree.leaf 1 0 0)))) (LTree.leaf 1 0 0))) (LTree.leaf 1 0 0)))

lemma check_S17_ok : checkLTree box_S17 tree_S17 = true := by decide +kernel

lemma sound_S17 {a d g : Fin 3 → ℝ} (ha : InBox box_S17 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S17 check_S17_ok ha hf

end Sphere.Work.M630
