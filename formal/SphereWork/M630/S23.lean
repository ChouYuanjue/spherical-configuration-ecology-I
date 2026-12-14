import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S23 : Box3 := ⟨⟨(-13475314125885), (-13199428458902)⟩, ⟨3353711560080, 3629597227063⟩, ⟨3629597227063, 3905482894047⟩⟩

private def tree_S23 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S23_ok : checkLTree box_S23 tree_S23 = true := by decide +kernel

lemma sound_S23 {a d g : Fin 3 → ℝ} (ha : InBox box_S23 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S23 check_S23_ok ha hf

end Sphere.Work.M630
