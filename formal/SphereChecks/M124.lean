import Lean
import SphereTasks.Part1B
import SphereProofs.M124

open Sphere.Tasks

example : M124 := @Sphere.Proofs.verifiedM124
#print axioms Sphere.Proofs.verifiedM124
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM124 | throwError "not a theorem Sphere.Proofs.verifiedM124"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M124 do throwError "wrong final target M124"
