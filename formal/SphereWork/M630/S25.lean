import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S25 : Box3 := ⟨⟨(-13751199792868), (-13475314125885)⟩, ⟨3629597227063, 3767540060555⟩, ⟨3629597227063, 3767540060555⟩⟩

private def tree_S25 : LTree :=
  (LTree.node 0 (-13613256959377) (LTree.node 1 3698568643809 (LTree.leaf 1 0 0) (LTree.node 2 3698568643809 (LTree.leaf 1 0 0) (LTree.node 0 (-13682228376123) (LTree.node 1 3733054352182 (LTree.leaf 1 0 0) (LTree.node 2 3733054352182 (LTree.leaf 1 0 0) (LTree.node 0 (-13716714084496) (LTree.node 1 3750297206368 (LTree.leaf 3 0 0) (LTree.node 2 3750297206368 (LTree.leaf 3 0 0) (LTree.node 0 (-13733956938682) (LTree.node 1 3758918633461 (LTree.node 2 3758918633461 (LTree.leaf 3 0 0) (LTree.node 0 (-13742578365775) (LTree.node 2 3763229347008 (LTree.leaf 3 0 0) (LTree.leaf 2 0 0)) (LTree.leaf 1 0 0))) (LTree.leaf 2 0 11228936887175)) (LTree.leaf 1 0 0)))) (LTree.leaf 1 0 0)))) (LTree.leaf 1 0 0)))) (LTree.leaf 1 0 0))

lemma check_S25_ok : checkLTree box_S25 tree_S25 = true := by decide +kernel

lemma sound_S25 {a d g : Fin 3 → ℝ} (ha : InBox box_S25 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S25 check_S25_ok ha hf

end Sphere.Work.M630
