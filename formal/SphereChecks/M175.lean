import Lean
import SphereTasks.Part1TamAngles
import SphereProofs.M175

open Sphere.Tasks

example : M175 := @Sphere.Proofs.verifiedM175
#print axioms Sphere.Proofs.verifiedM175
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM175 | throwError "not a theorem Sphere.Proofs.verifiedM175"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M175 do throwError "wrong final target M175"
