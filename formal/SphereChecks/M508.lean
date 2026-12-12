import Lean
import SphereTasks.Part5
import SphereProofs.M508

open Sphere.Tasks

example : M508 := @Sphere.Proofs.verifiedM508
#print axioms Sphere.Proofs.verifiedM508
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM508 | throwError "not a theorem Sphere.Proofs.verifiedM508"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M508 do throwError "wrong final target M508"
