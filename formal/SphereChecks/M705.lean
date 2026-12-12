import Lean
import SphereTasks.Part7
import SphereProofs.M705

open Sphere.Tasks

example : M705 := @Sphere.Proofs.verifiedM705
#print axioms Sphere.Proofs.verifiedM705
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM705 | throwError "not a theorem Sphere.Proofs.verifiedM705"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M705 do throwError "wrong final target M705"
