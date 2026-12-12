import Lean
import SphereTasks.Part3
import SphereProofs.M331

open Sphere.Tasks

example : M331 := @Sphere.Proofs.verifiedM331
#print axioms Sphere.Proofs.verifiedM331
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM331 | throwError "not a theorem Sphere.Proofs.verifiedM331"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M331 do throwError "wrong final target M331"
