import SphereTasks.Part8D

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM885 (hM884 : M884) : M885 := by
  intro X S D P R h cov localCover
  apply hM884 X S D P R h cov
  intro s x hx hp
  rcases localCover s with ok | ⟨a, b, ha, hb, sub⟩ | ⟨t, ht, f, hf⟩
  · exact (hp (ok x hx)).elim
  · rcases sub hx with hx' | hx'
    · exact ⟨a, ha, x, hx', hp⟩
    · exact ⟨b, hb, x, hx', hp⟩
  · exact ⟨t, ht, f x, (hf x hx).1, fun v => hp ((hf x hx).2 v)⟩

end Sphere.Proofs
