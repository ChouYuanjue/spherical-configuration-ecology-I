import Lean
import SphereTasks.Part4
import SphereProofs.M406

open Sphere.Tasks

example : M406 := @Sphere.Proofs.verifiedM406
#print axioms Sphere.Proofs.verifiedM406
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM406 | throwError "not a theorem Sphere.Proofs.verifiedM406"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M406 do throwError "wrong final target M406"
