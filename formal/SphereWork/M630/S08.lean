import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S08 : Box3 := ⟨⟨(-13751199792868), (-12647657124936)⟩, ⟨2801940226114, 3353711560080⟩, ⟨2801940226114, 3905482894047⟩⟩

private def tree_S08 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S08_ok : checkLTree box_S08 tree_S08 = true := by decide +kernel

lemma sound_S08 {a d g : Fin 3 → ℝ} (ha : InBox box_S08 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S08 check_S08_ok ha hf

end Sphere.Work.M630
