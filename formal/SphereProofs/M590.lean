import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5B

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM590 (hM159 : M159) (hM188 : M188) : M590 := by
  intro X hx lt
  have le : MaxLe X codeQ := fun i j hij => (lt i j hij).le
  obtain ⟨i,j,h,e⟩ := (hM159 (.inr rfl) codeQ Cycle hM188 X hx le).1.2
  exact (lt i j h).ne e.symm

end Sphere.Proofs
