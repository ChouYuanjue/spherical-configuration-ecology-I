import Lean
import SphereTasks.Part8D
import SphereProofs.M882

open Sphere.Tasks

example : M882 := @Sphere.Proofs.verifiedM882
#print axioms Sphere.Proofs.verifiedM882
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM882 | throwError "not a theorem Sphere.Proofs.verifiedM882"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M882 do throwError "wrong final target M882"
