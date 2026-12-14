import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S20 : Box3 := ⟨⟨(-13716714084496), (-13682228376123)⟩, ⟨3595111518690, 3629597227063⟩, ⟨3870997185674, 3905482894047⟩⟩

private def tree_S20 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S20_ok : checkLTree box_S20 tree_S20 = true := by decide +kernel

lemma sound_S20 {a d g : Fin 3 → ℝ} (ha : InBox box_S20 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S20 check_S20_ok ha hf

end Sphere.Work.M630
