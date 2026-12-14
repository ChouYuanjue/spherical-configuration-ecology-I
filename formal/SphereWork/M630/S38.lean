import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S38 : Box3 := ⟨⟨(-13475314125885), (-13199428458902)⟩, ⟨3629597227063, 3905482894047⟩, ⟨3629597227063, 3905482894047⟩⟩

private def tree_S38 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S38_ok : checkLTree box_S38 tree_S38 = true := by decide +kernel

lemma sound_S38 {a d g : Fin 3 → ℝ} (ha : InBox box_S38 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S38 check_S38_ok ha hf

end Sphere.Work.M630
