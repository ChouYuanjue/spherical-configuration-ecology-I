import Lean
import SphereTasks.Part4
import SphereProofs.M455

open Sphere.Tasks

example : M455 := @Sphere.Proofs.verifiedM455
#print axioms Sphere.Proofs.verifiedM455
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM455 | throwError "not a theorem Sphere.Proofs.verifiedM455"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M455 do throwError "wrong final target M455"
