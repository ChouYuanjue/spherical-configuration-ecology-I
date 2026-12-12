import Lean
import SphereTasks.Part1B
import SphereProofs.M121

open Sphere.Tasks

example : M121 := @Sphere.Proofs.verifiedM121
#print axioms Sphere.Proofs.verifiedM121
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM121 | throwError "not a theorem Sphere.Proofs.verifiedM121"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M121 do throwError "wrong final target M121"
