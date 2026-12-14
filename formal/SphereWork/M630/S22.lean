import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S22 : Box3 := ⟨⟨(-13613256959377), (-13475314125885)⟩, ⟨3353711560080, 3629597227063⟩, ⟨3767540060555, 3905482894047⟩⟩

private def tree_S22 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S22_ok : checkLTree box_S22 tree_S22 = true := by decide +kernel

lemma sound_S22 {a d g : Fin 3 → ℝ} (ha : InBox box_S22 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S22 check_S22_ok ha hf

end Sphere.Work.M630
