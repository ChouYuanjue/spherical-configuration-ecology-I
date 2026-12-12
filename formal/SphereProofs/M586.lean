import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5B

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM586 (hM159 : M159) (hM189 : M189) : M586 := by
  intro X hx lt
  have le : MaxLe X codeM := fun i j hij => (lt i j hij).le
  obtain ⟨i,j,h,e⟩ := (hM159 (.inl rfl) codeM hasSevenCodeEdges hM189 X hx le).1.2
  exact (lt i j h).ne e.symm

end Sphere.Proofs
