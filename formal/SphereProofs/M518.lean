import SphereTasks.Part1A
import SphereTasks.Part5B

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM518 (hM101 : M101) (hM517 : M517) (hM586 : M586)
    (hM587 : M587) (hM588 : M588) : M518 := by
  obtain ⟨_, _, hconfig, hvalue, _, _⟩ := hM517
  refine ⟨hvalue, hconfig, ?_⟩
  intro X hX
  apply codeComparison hX hvalue (hM586 X hX) (hM101 7 X optSeven).1
  intro heq
  exact hM588 X hX heq.1 (hM587 X hX heq)

end Sphere.Proofs
