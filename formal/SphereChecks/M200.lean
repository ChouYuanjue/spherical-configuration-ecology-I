import Lean
import SphereTasks.Part2
import SphereProofs.M200

open Sphere.Tasks

example : M200 := @Sphere.Proofs.verifiedM200
#print axioms Sphere.Proofs.verifiedM200
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM200 | throwError "not a theorem Sphere.Proofs.verifiedM200"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M200 do throwError "wrong final target M200"
