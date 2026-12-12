import Lean
import SphereTasks.Part3
import SphereProofs.M351

open Sphere.Tasks

example : M351 := @Sphere.Proofs.verifiedM351
#print axioms Sphere.Proofs.verifiedM351
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM351 | throwError "not a theorem Sphere.Proofs.verifiedM351"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M351 do throwError "wrong final target M351"
