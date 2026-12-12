import Lean
import SphereTasks.Part1B
import SphereProofs.M123

open Sphere.Tasks

example : M123 := @Sphere.Proofs.verifiedM123
#print axioms Sphere.Proofs.verifiedM123
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM123 | throwError "not a theorem Sphere.Proofs.verifiedM123"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M123 do throwError "wrong final target M123"
