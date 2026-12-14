import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S09 : Box3 := ⟨⟨(-13751199792868), (-12647657124936)⟩, ⟨3353711560080, 3905482894047⟩, ⟨2801940226114, 3353711560080⟩⟩

private def tree_S09 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S09_ok : checkLTree box_S09 tree_S09 = true := by decide +kernel

lemma sound_S09 {a d g : Fin 3 → ℝ} (ha : InBox box_S09 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S09 check_S09_ok ha hf

end Sphere.Work.M630
