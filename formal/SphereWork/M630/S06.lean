import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S06 : Box3 := ⟨⟨(-13751199792868), (-11544114457004)⟩, ⟨1698397558182, 2801940226114⟩, ⟨1698397558182, 3905482894047⟩⟩

private def tree_S06 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S06_ok : checkLTree box_S06 tree_S06 = true := by decide +kernel

lemma sound_S06 {a d g : Fin 3 → ℝ} (ha : InBox box_S06 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S06 check_S06_ok ha hf

end Sphere.Work.M630
