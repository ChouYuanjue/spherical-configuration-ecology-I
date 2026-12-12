import Lean
import SphereTasks.Part4
import SphereProofs.M439

open Sphere.Tasks

example : M439 := @Sphere.Proofs.verifiedM439
#print axioms Sphere.Proofs.verifiedM439
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM439 | throwError "not a theorem Sphere.Proofs.verifiedM439"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M439 do throwError "wrong final target M439"
