import Lean
import SphereTasks.Part1B
import SphereProofs.M132

open Sphere.Tasks

example : M132 := @Sphere.Proofs.verifiedM132
#print axioms Sphere.Proofs.verifiedM132
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM132 | throwError "not a theorem Sphere.Proofs.verifiedM132"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M132 do throwError "wrong final target M132"
