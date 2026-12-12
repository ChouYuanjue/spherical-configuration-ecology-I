import Lean
import SphereTasks.Part3
import SphereProofs.M306

open Sphere.Tasks

example : M306 := @Sphere.Proofs.verifiedM306
#print axioms Sphere.Proofs.verifiedM306
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM306 | throwError "not a theorem Sphere.Proofs.verifiedM306"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M306 do throwError "wrong final target M306"
