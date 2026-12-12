import Lean
import SphereTasks.Part1A
import SphereProofs.M102

open Sphere.Tasks

example : M102 := @Sphere.Proofs.verifiedM102
#print axioms Sphere.Proofs.verifiedM102
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM102 | throwError "not a theorem Sphere.Proofs.verifiedM102"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M102 do throwError "wrong final target M102"
