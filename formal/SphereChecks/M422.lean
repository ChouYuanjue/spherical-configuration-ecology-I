import Lean
import SphereTasks.Part4
import SphereProofs.M422

open Sphere.Tasks

example : M422 := @Sphere.Proofs.verifiedM422
#print axioms Sphere.Proofs.verifiedM422
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM422 | throwError "not a theorem Sphere.Proofs.verifiedM422"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M422 do throwError "wrong final target M422"
