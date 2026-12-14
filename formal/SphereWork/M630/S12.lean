import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S12 : Box3 := ⟨⟨(-13751199792868), (-13613256959377)⟩, ⟨3353711560080, 3491654393571⟩, ⟨3767540060555, 3905482894047⟩⟩

private def tree_S12 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S12_ok : checkLTree box_S12 tree_S12 = true := by decide +kernel

lemma sound_S12 {a d g : Fin 3 → ℝ} (ha : InBox box_S12 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S12 check_S12_ok ha hf

end Sphere.Work.M630
