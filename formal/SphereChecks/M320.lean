import Lean
import SphereTasks.Part3
import SphereProofs.M320

open Sphere.Tasks

example : M320 := @Sphere.Proofs.verifiedM320
#print axioms Sphere.Proofs.verifiedM320
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM320 | throwError "not a theorem Sphere.Proofs.verifiedM320"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M320 do throwError "wrong final target M320"
