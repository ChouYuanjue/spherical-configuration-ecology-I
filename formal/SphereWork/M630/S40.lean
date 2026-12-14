import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S40 : Box3 := ⟨⟨(-12647657124936), (-11544114457004)⟩, ⟨2801940226114, 3905482894047⟩, ⟨2801940226114, 3905482894047⟩⟩

private def tree_S40 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S40_ok : checkLTree box_S40 tree_S40 = true := by decide +kernel

lemma sound_S40 {a d g : Fin 3 → ℝ} (ha : InBox box_S40 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S40 check_S40_ok ha hf

end Sphere.Work.M630
