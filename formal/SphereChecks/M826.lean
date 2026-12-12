import Lean
import SphereTasks.Part8AB
import SphereProofs.M826

open Sphere.Tasks

example : M826 := @Sphere.Proofs.verifiedM826
#print axioms Sphere.Proofs.verifiedM826
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM826 | throwError "not a theorem Sphere.Proofs.verifiedM826"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M826 do throwError "wrong final target M826"
