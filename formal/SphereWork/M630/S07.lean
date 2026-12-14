import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S07 : Box3 := ⟨⟨(-13751199792868), (-11544114457004)⟩, ⟨2801940226114, 3905482894047⟩, ⟨1698397558182, 2801940226114⟩⟩

private def tree_S07 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S07_ok : checkLTree box_S07 tree_S07 = true := by decide +kernel

lemma sound_S07 {a d g : Fin 3 → ℝ} (ha : InBox box_S07 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S07 check_S07_ok ha hf

end Sphere.Work.M630
