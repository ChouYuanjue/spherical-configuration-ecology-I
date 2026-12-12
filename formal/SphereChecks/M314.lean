import Lean
import SphereTasks.Part3
import SphereProofs.M314

open Sphere.Tasks

example : M314 := @Sphere.Proofs.verifiedM314
#print axioms Sphere.Proofs.verifiedM314
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM314 | throwError "not a theorem Sphere.Proofs.verifiedM314"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M314 do throwError "wrong final target M314"
