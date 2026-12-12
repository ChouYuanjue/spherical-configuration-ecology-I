import Lean
import SphereTasks.Part4
import SphereProofs.M430

open Sphere.Tasks

example : M430 := @Sphere.Proofs.verifiedM430
#print axioms Sphere.Proofs.verifiedM430
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM430 | throwError "not a theorem Sphere.Proofs.verifiedM430"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M430 do throwError "wrong final target M430"
