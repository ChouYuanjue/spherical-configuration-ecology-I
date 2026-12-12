import SphereTasks.Part6B

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM608 (hM636 : M636) (hM637 : M637) (hM638 : M638) : M608 := by
  let e := Energy (dot (rieszFamily 1)) (n := 7)
  have comparison (X : Points 7) (hx : Configuration X) :
      e bipyramid ≤ e X ∧ (e X = e bipyramid → shape X = shape bipyramid) := by
    by_cases hcap : ∃ t ∈ InnerValues X, t ≤ -99/100
    · exact hM638.2 X hx hcap
    have hstrict : e bipyramid < e X := by
      by_cases hmid : ∃ t ∈ InnerValues X, t ≤ -9/10
      · apply hM637 X hx _ hmid
        intro t ht
        exact (lt_of_not_ge (fun h => hcap ⟨t, ht, h⟩)).le
      · apply hM636 X hx
        intro t ht
        exact (lt_of_not_ge (fun h => hmid ⟨t, ht, h⟩)).le
    exact ⟨hstrict.le, fun he => (hstrict.ne' he).elim⟩
  refine ⟨⟨hM638.1, fun X hx => (comparison X hx).1⟩, ?_⟩
  intro X hx
  obtain ⟨hle, heq⟩ := comparison X hx.1
  exact heq (le_antisymm (hx.2 bipyramid hM638.1) hle)

end Sphere.Proofs
