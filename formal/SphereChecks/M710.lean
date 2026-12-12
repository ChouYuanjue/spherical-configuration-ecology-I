import Lean
import SphereTasks.Part7
import SphereProofs.M710

open Sphere.Tasks

example : M710 := @Sphere.Proofs.verifiedM710
#print axioms Sphere.Proofs.verifiedM710
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM710 | throwError "not a theorem Sphere.Proofs.verifiedM710"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M710 do throwError "wrong final target M710"
