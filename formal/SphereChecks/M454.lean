import Lean
import SphereTasks.Part4
import SphereProofs.M454

open Sphere.Tasks

example : M454 := @Sphere.Proofs.verifiedM454
#print axioms Sphere.Proofs.verifiedM454
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM454 | throwError "not a theorem Sphere.Proofs.verifiedM454"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M454 do throwError "wrong final target M454"
