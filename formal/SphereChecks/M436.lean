import Lean
import SphereTasks.Part4
import SphereProofs.M436

open Sphere.Tasks

example : M436 := @Sphere.Proofs.verifiedM436
#print axioms Sphere.Proofs.verifiedM436
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM436 | throwError "not a theorem Sphere.Proofs.verifiedM436"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M436 do throwError "wrong final target M436"
