import Lean
import SphereTasks.Part1B
import SphereProofs.M136

open Sphere.Tasks

example : M136 := @Sphere.Proofs.verifiedM136
#print axioms Sphere.Proofs.verifiedM136
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM136 | throwError "not a theorem Sphere.Proofs.verifiedM136"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M136 do throwError "wrong final target M136"
