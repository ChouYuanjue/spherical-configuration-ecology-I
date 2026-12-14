import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S11 : Box3 := ⟨⟨(-13751199792868), (-13475314125885)⟩, ⟨3353711560080, 3629597227063⟩, ⟨3629597227063, 3767540060555⟩⟩

private def tree_S11 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S11_ok : checkLTree box_S11 tree_S11 = true := by decide +kernel

lemma sound_S11 {a d g : Fin 3 → ℝ} (ha : InBox box_S11 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S11 check_S11_ok ha hf

end Sphere.Work.M630
