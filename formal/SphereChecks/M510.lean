import Lean
import SphereTasks.Part5
import SphereProofs.M510

open Sphere.Tasks

example : M510 := @Sphere.Proofs.verifiedM510
#print axioms Sphere.Proofs.verifiedM510
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM510 | throwError "not a theorem Sphere.Proofs.verifiedM510"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M510 do throwError "wrong final target M510"
