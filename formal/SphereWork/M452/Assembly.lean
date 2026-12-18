import SphereTasks.Part4
import SphereWork.M452.C3v
import SphereWork.M452.D5h
import SphereWork.M452.Shape
import SphereWork.M452.Theta
import SphereWork.M452.Uniqueness

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs
namespace M452Aux

open Sphere.Tasks

lemma rectAB_of_rect {a b x : ℝ} (hroot : firstRingRoot x) (hxlt : x < a)
    (ha31 : a < 0.31) (hb58 : 0.58 < b) (hb69 : b < 0.69) : rectAB a b := by
  unfold firstRingRoot at hroot
  exact ⟨by linarith [hroot.1], ha31, hb58, hb69⟩

/-- The full type/existence conclusion of the second conjunct of M452, using the
five-input rectangle theorem of the swarm and the C3v classification. -/
lemma second_branch_type_exist
    (hM443 : M443) (hM444 : M444) (hM448 : M448) (hM449 : M449) (hM450 : M450)
    (hM402 : M402) (hM442 : M442) {f : ℝ → ℝ} (hf : Spectrum f)
    {X : Points 7} (hmin : Minimum (dot f) X) (hrot : rotOrder X 3) :
    HasType X C3v [1, 3, 3] ∧
      (∃ a b x, firstRingRoot x ∧ x < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69 ∧
        shape X = shape (triangles7 a (-b) (Real.pi / 3))) := by
  have hno5 : ¬ rotOrder X 5 :=
    not_rotOrder5_of_rotOrder3 hf hmin hrot hM442
  obtain ⟨a, b, x, hroot, hxlt, ha31, hb58, hb69, hshape⟩ :=
    M452Rect.rectangle_of_minimum hM443 hM444 hM448 hM449 hM450 hM402 hf hmin hrot hno5
  have hrect : rectAB a b := rectAB_of_rect hroot hxlt ha31 hb58 hb69
  have hshapeT : shape X = shape (triS a b) := by
    simpa [triS] using hshape
  have hconf : Configuration (triS a b) := configuration_of_shape_eq hmin.1 hshapeT
  have htypeT : HasType (triS a b) C3v [1, 3, 3] := hasType_triS hrect hconf
  have htypeX : HasType X C3v [1, 3, 3] :=
    (hasType_iff_shape_eq hshapeT C3v [1, 3, 3]).mpr htypeT
  exact ⟨htypeX, a, b, x, hroot, hxlt, ha31, hb58, hb69, hshape⟩

/-- Uniqueness of the canonical parameters for two global minima with threefold rotation. -/
lemma second_branch_unique
    (hM443 : M443) (hM444 : M444) (hM448 : M448) (hM449 : M449) (hM450 : M450)
    (hM402 : M402) (hM442 : M442) {f : ℝ → ℝ} (hf : Spectrum f)
    (hcurv : ∀ a b u v, ringBox a b → (∃ x, firstRingRoot x ∧ x ≤ a) →
      (u : ℝ) ≠ 0 ∨ v ≠ 0 → 0 < ringCurvature f a b u v)
    {X Y : Points 7} (hminX : Minimum (dot f) X) (hrotX : rotOrder X 3)
    (hminY : Minimum (dot f) Y) (hrotY : rotOrder Y 3) :
    shape Y = shape X := by
  have hno5X : ¬ rotOrder X 5 :=
    not_rotOrder5_of_rotOrder3 hf hminX hrotX hM442
  have hno5Y : ¬ rotOrder Y 5 :=
    not_rotOrder5_of_rotOrder3 hf hminY hrotY hM442
  obtain ⟨a, b, x, hxroot, hxlt, ha31, hb58, hb69, hshX⟩ :=
    M452Rect.rectangle_of_minimum hM443 hM444 hM448 hM449 hM450 hM402 hf hminX hrotX hno5X
  obtain ⟨a', b', x', hx'root, hx'lt, ha'31, hb'58, hb'69, hshY⟩ :=
    M452Rect.rectangle_of_minimum hM443 hM444 hM448 hM449 hM450 hM402 hf hminY hrotY hno5Y
  have hx21 : 0.21 < x := by unfold firstRingRoot at hxroot; linarith [hxroot.1]
  have hx'21 : 0.21 < x' := by unfold firstRingRoot at hx'root; linarith [hx'root.1]
  have ha : 0.21 < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69 :=
    ⟨by linarith, ha31, hb58, hb69⟩
  have ha' : 0.21 < a' ∧ a' < 0.31 ∧ 0.58 < b' ∧ b' < 0.69 :=
    ⟨by linarith, ha'31, hb'58, hb'69⟩
  have heq := params_eq_of_two_minima hM450 hf hminX hminY ha ha' hshX hshY hcurv
  rw [hshY, hshX, heq.1, heq.2]

end M452Aux
end Sphere.Proofs
