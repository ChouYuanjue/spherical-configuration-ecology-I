import Lean
import SphereTasks.Part7
import SphereProofs.M725

open Sphere.Tasks

example : M725 := @Sphere.Proofs.verifiedM725
#print axioms Sphere.Proofs.verifiedM725
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM725 | throwError "not a theorem Sphere.Proofs.verifiedM725"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M725 do throwError "wrong final target M725"
