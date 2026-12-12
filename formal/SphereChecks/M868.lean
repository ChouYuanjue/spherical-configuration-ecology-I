import Lean
import SphereTasks.Part8C
import SphereProofs.M868

open Sphere.Tasks

example : M868 := @Sphere.Proofs.verifiedM868
#print axioms Sphere.Proofs.verifiedM868
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM868 | throwError "not a theorem Sphere.Proofs.verifiedM868"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M868 do throwError "wrong final target M868"
