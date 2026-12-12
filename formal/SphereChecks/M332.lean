import Lean
import SphereTasks.Part3
import SphereProofs.M332

open Sphere.Tasks

example : M332 := @Sphere.Proofs.verifiedM332
#print axioms Sphere.Proofs.verifiedM332
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM332 | throwError "not a theorem Sphere.Proofs.verifiedM332"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M332 do throwError "wrong final target M332"
