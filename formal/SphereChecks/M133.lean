import Lean
import SphereTasks.Part1B
import SphereProofs.M133

open Sphere.Tasks

example : M133 := @Sphere.Proofs.verifiedM133
#print axioms Sphere.Proofs.verifiedM133
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM133 | throwError "not a theorem Sphere.Proofs.verifiedM133"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M133 do throwError "wrong final target M133"
