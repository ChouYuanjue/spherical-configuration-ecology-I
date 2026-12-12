import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M167

open Sphere.Tasks

example : M167 := @Sphere.Proofs.verifiedM167
#print axioms Sphere.Proofs.verifiedM167
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM167 | throwError "not a theorem Sphere.Proofs.verifiedM167"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M167 do throwError "wrong final target M167"
