import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S13 : Box3 := ⟨⟨(-13751199792868), (-13613256959377)⟩, ⟨3491654393571, 3560625810317⟩, ⟨3767540060555, 3905482894047⟩⟩

private def tree_S13 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S13_ok : checkLTree box_S13 tree_S13 = true := by decide +kernel

lemma sound_S13 {a d g : Fin 3 → ℝ} (ha : InBox box_S13 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S13 check_S13_ok ha hf

end Sphere.Work.M630
