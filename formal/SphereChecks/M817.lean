import Lean
import SphereTasks.Part8AB
import SphereProofs.M817

open Sphere.Tasks

example : M817 := @Sphere.Proofs.verifiedM817
#print axioms Sphere.Proofs.verifiedM817
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM817 | throwError "not a theorem Sphere.Proofs.verifiedM817"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M817 do throwError "wrong final target M817"
