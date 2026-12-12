import SphereTasks.Part8D

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM884 : M884 := by
  intro X S D P R h cov step x hx
  by_contra hp
  obtain ⟨s, hs⟩ := cov x hx
  let Bad := fun k : ℕ => ∃ t, h t = k ∧ ∃ y ∈ R t, ¬ P y
  have bad : ∃ k, Bad k := ⟨h s, s, rfl, x, hs, hp⟩
  classical
  obtain ⟨t, ht, y, hy, hpy⟩ := Nat.find_spec bad
  obtain ⟨u, hu, z, hz, hpz⟩ := step t y hy hpy
  exact (Nat.find_min bad (hu.trans_eq ht)) ⟨u, rfl, z, hz, hpz⟩

end Sphere.Proofs
