import SphereWork.M630.Core

namespace Sphere.Work.M630

open Sphere.Tasks

def box_S21 : Box3 := ⟨⟨(-13682228376123), (-13613256959377)⟩, ⟨3560625810317, 3629597227063⟩, ⟨3836511477301, 3905482894047⟩⟩

private def tree_S21 : LTree :=
  (LTree.leaf 1 0 0)

lemma check_S21_ok : checkLTree box_S21 tree_S21 = true := by decide +kernel

lemma sound_S21 {a d g : Fin 3 → ℝ} (ha : InBox box_S21 a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux tree_S21 check_S21_ok ha hf

end Sphere.Work.M630
