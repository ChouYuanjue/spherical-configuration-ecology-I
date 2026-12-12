import Lean
import SphereTasks.Part8C
import SphereProofs.M851

open Sphere.Tasks

example : M851 := @Sphere.Proofs.verifiedM851
#print axioms Sphere.Proofs.verifiedM851
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM851 | throwError "not a theorem Sphere.Proofs.verifiedM851"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M851 do throwError "wrong final target M851"
