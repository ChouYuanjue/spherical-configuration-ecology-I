import Lean
import SphereTasks.Part1B
import SphereProofs.M135

open Sphere.Tasks

example : M135 := @Sphere.Proofs.verifiedM135
#print axioms Sphere.Proofs.verifiedM135
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM135 | throwError "not a theorem Sphere.Proofs.verifiedM135"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M135 do throwError "wrong final target M135"
