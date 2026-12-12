import Lean
import SphereTasks.Part1TamCases
import SphereProofs.M179

open Sphere.Tasks

example : M179 := @Sphere.Proofs.verifiedM179
#print axioms Sphere.Proofs.verifiedM179
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM179 | throwError "not a theorem Sphere.Proofs.verifiedM179"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M179 do throwError "wrong final target M179"
