import Lean
import SphereTasks.Part8AB
import SphereProofs.M806

open Sphere.Tasks

example : M806 := @Sphere.Proofs.verifiedM806
#print axioms Sphere.Proofs.verifiedM806
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM806 | throwError "not a theorem Sphere.Proofs.verifiedM806"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M806 do throwError "wrong final target M806"
