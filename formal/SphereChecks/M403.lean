import Lean
import SphereTasks.Part4
import SphereProofs.M403

open Sphere.Tasks

example : M403 := @Sphere.Proofs.verifiedM403
#print axioms Sphere.Proofs.verifiedM403
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM403 | throwError "not a theorem Sphere.Proofs.verifiedM403"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M403 do throwError "wrong final target M403"
