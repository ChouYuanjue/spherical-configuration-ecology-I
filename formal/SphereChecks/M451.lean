import Lean
import SphereTasks.Part4
import SphereProofs.M451

open Sphere.Tasks

example : M451 := @Sphere.Proofs.verifiedM451
#print axioms Sphere.Proofs.verifiedM451
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM451 | throwError "not a theorem Sphere.Proofs.verifiedM451"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M451 do throwError "wrong final target M451"
