import Lean
import SphereTasks.Part8C
import SphereProofs.M853

open Sphere.Tasks

example : M853 := @Sphere.Proofs.verifiedM853
#print axioms Sphere.Proofs.verifiedM853
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM853 | throwError "not a theorem Sphere.Proofs.verifiedM853"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M853 do throwError "wrong final target M853"
