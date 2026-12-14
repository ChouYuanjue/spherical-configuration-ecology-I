import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S41 : Box3 := ⟨⟨(-11544114457004), (-9337029121140)⟩, ⟨1698397558182, 3905482894047⟩, ⟨1698397558182, 3905482894047⟩⟩

private def tree_S41 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S41_ok : checkLTree box_S41 tree_S41 = true := by decide +kernel

lemma sound_S41 {a d g : Fin 3 → ℝ} (ha : InBox box_S41 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S41 check_S41_ok ha hf

end Sphere.Work.M630
