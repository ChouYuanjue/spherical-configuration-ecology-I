import Lean
import SphereTasks.Part3
import SphereProofs.M329

open Sphere.Tasks

example : M329 := @Sphere.Proofs.verifiedM329
#print axioms Sphere.Proofs.verifiedM329
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM329 | throwError "not a theorem Sphere.Proofs.verifiedM329"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M329 do throwError "wrong final target M329"
