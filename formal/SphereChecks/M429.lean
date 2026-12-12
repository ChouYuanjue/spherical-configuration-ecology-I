import Lean
import SphereTasks.Part4
import SphereProofs.M429

open Sphere.Tasks

example : M429 := @Sphere.Proofs.verifiedM429
#print axioms Sphere.Proofs.verifiedM429
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM429 | throwError "not a theorem Sphere.Proofs.verifiedM429"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M429 do throwError "wrong final target M429"
