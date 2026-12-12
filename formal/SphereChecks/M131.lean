import Lean
import SphereTasks.Part1B
import SphereProofs.M131

open Sphere.Tasks

example : M131 := @Sphere.Proofs.verifiedM131
#print axioms Sphere.Proofs.verifiedM131
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM131 | throwError "not a theorem Sphere.Proofs.verifiedM131"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M131 do throwError "wrong final target M131"
