import Lean
import SphereTasks.Part2
import SphereProofs.M205

open Sphere.Tasks

example : M205 := @Sphere.Proofs.verifiedM205
#print axioms Sphere.Proofs.verifiedM205
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM205 | throwError "not a theorem Sphere.Proofs.verifiedM205"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M205 do throwError "wrong final target M205"
