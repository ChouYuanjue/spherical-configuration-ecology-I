import Lean
import SphereTasks.Part6
import SphereProofs.M611

open Sphere.Tasks

example : M611 := @Sphere.Proofs.verifiedM611
#print axioms Sphere.Proofs.verifiedM611
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM611 | throwError "not a theorem Sphere.Proofs.verifiedM611"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M611 do throwError "wrong final target M611"
