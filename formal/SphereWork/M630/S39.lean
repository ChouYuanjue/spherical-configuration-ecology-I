import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S39 : Box3 := ⟨⟨(-13199428458902), (-12647657124936)⟩, ⟨3353711560080, 3905482894047⟩, ⟨3353711560080, 3905482894047⟩⟩

private def tree_S39 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S39_ok : checkLTree box_S39 tree_S39 = true := by decide +kernel

lemma sound_S39 {a d g : Fin 3 → ℝ} (ha : InBox box_S39 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S39 check_S39_ok ha hf

end Sphere.Work.M630
