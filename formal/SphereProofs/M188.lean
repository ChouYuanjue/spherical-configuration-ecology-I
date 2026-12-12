import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM188 (hM150 : M150) (hM186 : M186) (hM187 : M187) : M188 := by
  intro X t hx he ht hq hb
  have hlo := (hM150 (Or.inr rfl) X t hx he.1).2 rfl
  rcases hM186 X t ⟨hx,he,ht,hq,hb⟩ (.inr ⟨rfl,hlo⟩) with ⟨h,_,_⟩ | ⟨_,rfl,hD⟩
  · exact ((by decide : (8 : ℕ) ≠ 7) h).elim
  · exact ⟨rfl,hM187.2 X hD⟩

end Sphere.Proofs
