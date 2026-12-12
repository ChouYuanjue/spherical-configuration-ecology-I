import Lean
import SphereTasks.Part8D
import SphereProofs.M884

open Sphere.Tasks

example : M884 := @Sphere.Proofs.verifiedM884
#print axioms Sphere.Proofs.verifiedM884
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM884 | throwError "not a theorem Sphere.Proofs.verifiedM884"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M884 do throwError "wrong final target M884"
