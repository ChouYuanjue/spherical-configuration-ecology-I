import Lean
import SphereTasks.Part8D
import SphereProofs.M883

open Sphere.Tasks

example : M883 := @Sphere.Proofs.verifiedM883
#print axioms Sphere.Proofs.verifiedM883
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM883 | throwError "not a theorem Sphere.Proofs.verifiedM883"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M883 do throwError "wrong final target M883"
