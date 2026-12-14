import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S42 : Box3 := ⟨⟨(-9337029121140), (-4922858449411)⟩, ⟨(-508687777682), 3905482894047⟩, ⟨(-508687777682), 3905482894047⟩⟩

private def tree_S42 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S42_ok : checkLTree box_S42 tree_S42 = true := by decide +kernel

lemma sound_S42 {a d g : Fin 3 → ℝ} (ha : InBox box_S42 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S42 check_S42_ok ha hf

end Sphere.Work.M630
