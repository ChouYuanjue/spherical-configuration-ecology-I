import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M165

open Sphere.Tasks

example : M165 := @Sphere.Proofs.verifiedM165
#print axioms Sphere.Proofs.verifiedM165
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM165 | throwError "not a theorem Sphere.Proofs.verifiedM165"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M165 do throwError "wrong final target M165"
