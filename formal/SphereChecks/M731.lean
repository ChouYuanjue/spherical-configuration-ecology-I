import Lean
import SphereTasks.Part7
import SphereProofs.M731

open Sphere.Tasks

example : M731 := @Sphere.Proofs.verifiedM731
#print axioms Sphere.Proofs.verifiedM731
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM731 | throwError "not a theorem Sphere.Proofs.verifiedM731"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M731 do throwError "wrong final target M731"
