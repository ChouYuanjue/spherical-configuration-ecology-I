import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M166

open Sphere.Tasks

example : M166 := @Sphere.Proofs.verifiedM166
#print axioms Sphere.Proofs.verifiedM166
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM166 | throwError "not a theorem Sphere.Proofs.verifiedM166"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M166 do throwError "wrong final target M166"
