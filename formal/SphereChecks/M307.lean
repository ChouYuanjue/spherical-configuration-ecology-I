import Lean
import SphereTasks.Part3
import SphereProofs.M307

open Sphere.Tasks

example : M307 := @Sphere.Proofs.verifiedM307
#print axioms Sphere.Proofs.verifiedM307
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM307 | throwError "not a theorem Sphere.Proofs.verifiedM307"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M307 do throwError "wrong final target M307"
