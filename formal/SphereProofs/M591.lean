import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5B

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM591 (hM159 : M159) (hM188 : M188) (hM192 : M192) : M591 := by
  intro X hx he
  exact hM192 X hx (hM159 (.inr rfl) codeQ Cycle hM188 X hx he.1).2

end Sphere.Proofs
