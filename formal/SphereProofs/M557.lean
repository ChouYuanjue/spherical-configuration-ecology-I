import SphereTasks.Part5C
namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM557 (hM592 : M592) (hM593 : M593) (hM594 : M594) (hM595 : M595) : M557 := by
  intro p hp
  obtain ⟨h, hh, _⟩ := hM592 p hp
  have cmp : ∀ X : Points 8, Configuration X →
      Energy (dot (rieszNormal p)) (antiprism h) ≤ Energy (dot (rieszNormal p)) X ∧
      (Energy (dot (rieszNormal p)) (antiprism h) = Energy (dot (rieszNormal p)) X →
        shape X = shape (antiprism h)) := by
    rcases hp.eq_or_lt with hp0 | hp'
    · subst p
      exact hM593 h hh
    · exact fun X hx => ⟨hM594 p h hp' hh X hx, hM595 p h hp' hh X hx⟩
  refine ⟨h, hh.1, ⟨hh.2.1, fun X hx => (cmp X hx).1⟩, ?_⟩
  intro X hx
  exact (cmp X hx.1).2 (le_antisymm (cmp X hx.1).1 (hx.2 _ hh.2.1))

end Sphere.Proofs
