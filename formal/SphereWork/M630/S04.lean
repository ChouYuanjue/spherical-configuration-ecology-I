import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S04 : Box3 := ⟨⟨(-13751199792868), (-9337029121140)⟩, ⟨(-508687777682), 1698397558182⟩, ⟨(-508687777682), 3905482894047⟩⟩

private def tree_S04 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S04_ok : checkLTree box_S04 tree_S04 = true := by decide +kernel

lemma sound_S04 {a d g : Fin 3 → ℝ} (ha : InBox box_S04 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S04 check_S04_ok ha hf

end Sphere.Work.M630
