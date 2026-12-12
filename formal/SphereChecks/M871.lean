import Lean
import SphereTasks.Part8C
import SphereProofs.M871

open Sphere.Tasks

example : M871 := @Sphere.Proofs.verifiedM871
#print axioms Sphere.Proofs.verifiedM871
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM871 | throwError "not a theorem Sphere.Proofs.verifiedM871"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M871 do throwError "wrong final target M871"
