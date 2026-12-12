import Lean
import SphereTasks.Part4
import SphereProofs.M405

open Sphere.Tasks

example : M405 := @Sphere.Proofs.verifiedM405
#print axioms Sphere.Proofs.verifiedM405
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM405 | throwError "not a theorem Sphere.Proofs.verifiedM405"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M405 do throwError "wrong final target M405"
