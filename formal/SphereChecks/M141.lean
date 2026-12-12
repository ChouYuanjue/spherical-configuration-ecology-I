import Lean
import SphereTasks.Part1B
import SphereProofs.M141

open Sphere.Tasks

example : M141 := @Sphere.Proofs.verifiedM141
#print axioms Sphere.Proofs.verifiedM141
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM141 | throwError "not a theorem Sphere.Proofs.verifiedM141"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M141 do throwError "wrong final target M141"
