import Lean
import SphereTasks.Part4
import SphereProofs.M432

open Sphere.Tasks

example : M432 := @Sphere.Proofs.verifiedM432
#print axioms Sphere.Proofs.verifiedM432
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM432 | throwError "not a theorem Sphere.Proofs.verifiedM432"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M432 do throwError "wrong final target M432"
