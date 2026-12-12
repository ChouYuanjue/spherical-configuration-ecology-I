import SphereTasks.Part1TamCases
import SphereTasks.Part5
import SphereTasks.Part5B

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM588 (hM517 : M517) (hM190 : M190) (hM191 : M191) : M588 := by
  rintro X hx _ ⟨p,hp⟩
  have hy : Configuration (X ∘ p) := ⟨hx.1.comp p.injective, fun i => hx.2 (p i)⟩
  have eq := hM191 _ optSeven hy hM517.2.2.1 hp hM190
  refine ⟨p.symm, ?_⟩
  intro i j
  simpa using eq (p.symm i) (p.symm j)

end Sphere.Proofs
