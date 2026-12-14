import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S05 : Box3 := ⟨⟨(-13751199792868), (-9337029121140)⟩, ⟨1698397558182, 3905482894047⟩, ⟨(-508687777682), 1698397558182⟩⟩

private def tree_S05 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S05_ok : checkLTree box_S05 tree_S05 = true := by decide +kernel

lemma sound_S05 {a d g : Fin 3 → ℝ} (ha : InBox box_S05 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S05 check_S05_ok ha hf

end Sphere.Work.M630
