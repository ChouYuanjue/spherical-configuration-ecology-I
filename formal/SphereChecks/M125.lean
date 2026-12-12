import Lean
import SphereTasks.Part1B
import SphereProofs.M125

open Sphere.Tasks

example : M125 := @Sphere.Proofs.verifiedM125
#print axioms Sphere.Proofs.verifiedM125
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM125 | throwError "not a theorem Sphere.Proofs.verifiedM125"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M125 do throwError "wrong final target M125"
