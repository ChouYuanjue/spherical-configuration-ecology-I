import Lean
import SphereTasks.Part2
import SphereProofs.M202

open Sphere.Tasks

example : M202 := @Sphere.Proofs.verifiedM202
#print axioms Sphere.Proofs.verifiedM202
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM202 | throwError "not a theorem Sphere.Proofs.verifiedM202"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M202 do throwError "wrong final target M202"
