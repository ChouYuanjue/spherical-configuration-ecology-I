import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S03 : Box3 := ⟨⟨(-13751199792868), (-4922858449411)⟩, ⟨(-508687777682), 3905482894047⟩, ⟨(-4922858449411), (-508687777682)⟩⟩

private def tree_S03 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S03_ok : checkLTree box_S03 tree_S03 = true := by decide +kernel

lemma sound_S03 {a d g : Fin 3 → ℝ} (ha : InBox box_S03 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S03 check_S03_ok ha hf

end Sphere.Work.M630
