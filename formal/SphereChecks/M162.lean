import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M162

open Sphere.Tasks

example : M162 := @Sphere.Proofs.verifiedM162
#print axioms Sphere.Proofs.verifiedM162
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM162 | throwError "not a theorem Sphere.Proofs.verifiedM162"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M162 do throwError "wrong final target M162"
