import Lean
import SphereTasks.Part3
import SphereProofs.M353

open Sphere.Tasks

example : M353 := @Sphere.Proofs.verifiedM353
#print axioms Sphere.Proofs.verifiedM353
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM353 | throwError "not a theorem Sphere.Proofs.verifiedM353"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M353 do throwError "wrong final target M353"
