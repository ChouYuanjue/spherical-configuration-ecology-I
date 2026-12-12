import Lean
import SphereTasks.Part4
import SphereProofs.M413

open Sphere.Tasks

example : M413 := @Sphere.Proofs.verifiedM413
#print axioms Sphere.Proofs.verifiedM413
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM413 | throwError "not a theorem Sphere.Proofs.verifiedM413"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M413 do throwError "wrong final target M413"
