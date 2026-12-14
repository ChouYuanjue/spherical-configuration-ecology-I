import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S10 : Box3 := ⟨⟨(-13751199792868), (-13199428458902)⟩, ⟨3353711560080, 3629597227063⟩, ⟨3353711560080, 3629597227063⟩⟩

private def tree_S10 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S10_ok : checkLTree box_S10 tree_S10 = true := by decide +kernel

lemma sound_S10 {a d g : Fin 3 → ℝ} (ha : InBox box_S10 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S10 check_S10_ok ha hf

end Sphere.Work.M630
