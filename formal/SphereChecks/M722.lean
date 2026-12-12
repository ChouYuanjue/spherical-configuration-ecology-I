import Lean
import SphereTasks.Part7
import SphereProofs.M722

open Sphere.Tasks

example : M722 := @Sphere.Proofs.verifiedM722
#print axioms Sphere.Proofs.verifiedM722
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM722 | throwError "not a theorem Sphere.Proofs.verifiedM722"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M722 do throwError "wrong final target M722"
