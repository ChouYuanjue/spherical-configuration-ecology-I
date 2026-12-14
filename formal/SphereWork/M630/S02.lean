import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S02 : Box3 := ⟨⟨(-13751199792868), (-4922858449411)⟩, ⟨(-4922858449411), (-508687777682)⟩, ⟨(-4922858449411), 3905482894047⟩⟩

private def tree_S02 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S02_ok : checkLTree box_S02 tree_S02 = true := by decide +kernel

lemma sound_S02 {a d g : Fin 3 → ℝ} (ha : InBox box_S02 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S02 check_S02_ok ha hf

end Sphere.Work.M630
