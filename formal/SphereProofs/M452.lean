import SphereTasks.Part4
import SphereWork.M452.Assembly
import SphereWork.M452.Positivity

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM452 (hM443 : M443) (hM444 : M444) (hM448 : M448) (hM449 : M449)
    (hM450 : M450) (hM451 : M451) (hM402 : M402) (hM401 : M401) (hM442 : M442) : M452 := by
  intro f hf
  have hcurv : ∀ a b u v, ringBox a b → (∃ x, firstRingRoot x ∧ x ≤ a) →
      (u : ℝ) ≠ 0 ∨ v ≠ 0 → 0 < ringCurvature f a b u v :=
    fun a b u v hbox hroot huv =>
      M452Curv.ringCurvature_pos_of_spectrum hM401 hM451 hf hbox hroot huv
  refine ⟨hcurv, ?_⟩
  intro X hminX hrotX
  have hb := M452Aux.second_branch_type_exist
    hM443 hM444 hM448 hM449 hM450 hM402 hM442 hf hminX hrotX
  refine ⟨hb.1, hb.2, ?_⟩
  intro Y hminY hrotY
  exact M452Aux.second_branch_unique
    hM443 hM444 hM448 hM449 hM450 hM402 hM442 hf hcurv hminX hrotX hminY hrotY

end Sphere.Proofs
