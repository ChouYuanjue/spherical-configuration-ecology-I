import Lean
import SphereTasks.Part2
import SphereProofs.M203

open Sphere.Tasks

example : M203 := @Sphere.Proofs.verifiedM203
#print axioms Sphere.Proofs.verifiedM203
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM203 | throwError "not a theorem Sphere.Proofs.verifiedM203"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M203 do throwError "wrong final target M203"
