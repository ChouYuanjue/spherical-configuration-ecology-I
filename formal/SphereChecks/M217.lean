import Lean
import SphereTasks.Part2
import SphereProofs.M217

open Sphere.Tasks

example : M217 := @Sphere.Proofs.verifiedM217
#print axioms Sphere.Proofs.verifiedM217
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM217 | throwError "not a theorem Sphere.Proofs.verifiedM217"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M217 do throwError "wrong final target M217"
